module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Ursino, "Comparing the Automorphism
   Group of the Measure Algebra with Some Groups Related to the Infinite Permutation Group of
   the Natural Numbers", arXiv:math/0312472, https://arxiv.org/abs/math/0312472. Original paper
   copyright (c) 2003 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_math_0312472.Defs
public import Papers.arxiv_math_0312472.GroupSupport
public import Papers.arxiv_math_0312472.NearPermutations
public import Papers.arxiv_math_0312472.MeasureAlgebraSupport

import Mathlib.Data.Nat.Nth

/-!
# Main Non-Isomorphism Theorems (`arXiv:math/0312472v2`)

This module proves:
- **Lemma 4.1** (`omega1_chain_powNatModFin`): `𝒫(ℕ)/fin` contains a strictly increasing
  `ω₁`-chain.
- **Theorem 1.1** (`main_intro`): Neither `Aut(ℳ)` nor `MPAut(ℳ)` is isomorphic, as an abstract
  group, to `T_ω^*` or `S_ω^*`.
- **Theorem 4.2** (`rubin_generalization`): Any locally moving subgroup `G ≤ Aut(ℬ)` of a complete
  atomless Boolean algebra `ℬ` with no strictly increasing `ω₁`-chain is isomorphic to neither
  `T_ω^*` nor `S_ω^*`.
- Unconditional non-vacuity witnesses (`witness_lebesgue_MPAut_satisfies_rubin`,
  `witness_nontrivial_groups`).
-/

public section

namespace Papers.arxiv_math_0312472

open scoped Cardinal

/-! ### 1. Lemma 4.1: Strictly Increasing `ω₁`-Chain in `𝒫(ℕ)/fin` -/

section Omega1Chain

private abbrev Omega1Iio : Type 1 :=
  Set.Iio (Cardinal.aleph.{0} 1).ord

private def GoodPrefix (α : Omega1Iio) (prev : ∀ β : Omega1Iio, β < α → Set ℕ) : Prop :=
  ∀ (β : Omega1Iio) (hβ : β < α),
    (prev β hβ).Infinite ∧
      ∀ (γ : Omega1Iio) (hγ : γ < α), γ < β →
        (prev β hβ \ prev γ hγ).Finite ∧ (prev γ hγ \ prev β hβ).Infinite

private lemma countable_Iio_of_lt_aleph_one {α : Ordinal.{0}}
    (hα : α < (Cardinal.aleph.{0} 1).ord) : Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff, Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}]
  exact Cardinal.lift_le.mpr (Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα))

private lemma countable_subtype_lt {α : Omega1Iio} :
    Countable { β : Omega1Iio // β < α } := by
  have : Countable (Set.Iio α.1) := countable_Iio_of_lt_aleph_one α.2
  refine Function.Injective.countable (f := fun β : { β : Omega1Iio // β < α } =>
    (⟨β.1.1, β.2⟩ : Set.Iio α.1)) ?_
  intro β₁ β₂ h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iio α.1 => x.1) h))

private lemma limit_diag_infinite {α : Omega1Iio} (prev : ∀ β : Omega1Iio, β < α → Set ℕ)
    (hgood : GoodPrefix α prev) (γ : ℕ → { β : Omega1Iio // β < α }) (hγ_mono : StrictMono γ)
    (n : ℕ) :
    ((⋂ j ∈ Finset.range (n + 1), prev (γ j).1 (γ j).2) \
      prev (γ (n + 1)).1 (γ (n + 1)).2).Infinite := by
  let I : Set ℕ := ⋂ j ∈ Finset.range (n + 1), prev (γ j).1 (γ j).2
  have hdiff_fin : (prev (γ n).1 (γ n).2 \ I).Finite := by
    have heq : prev (γ n).1 (γ n).2 \ I =
        ⋃ j ∈ Finset.range (n + 1), (prev (γ n).1 (γ n).2 \ prev (γ j).1 (γ j).2) := by
      ext x
      simp only [I, Set.mem_sdiff, Set.mem_iInter, Finset.mem_range, not_forall,
        Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxn, j, hj, hxj⟩
        exact ⟨j, hj, hxn, hxj⟩
      · rintro ⟨j, hj, hxn, hxj⟩
        exact ⟨hxn, j, hj, hxj⟩
    rw [heq]
    refine (Finset.finite_toSet (Finset.range (n + 1))).biUnion fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_eq_of_le hj_le with hlt | rfl
    · exact ((hgood (γ n).1 (γ n).2).2 (γ j).1 (γ j).2 (hγ_mono hlt)).1
    · simp
  have hstep_inf : (prev (γ n).1 (γ n).2 \ prev (γ (n + 1)).1 (γ (n + 1)).2).Infinite :=
    ((hgood (γ (n + 1)).1 (γ (n + 1)).2).2 (γ n).1 (γ n).2 (hγ_mono (Nat.lt_succ_self n))).2
  refine (hstep_inf.sdiff hdiff_fin).mono ?_
  rintro x ⟨⟨hx_n, hx_n1⟩, hx_not_diff⟩
  refine ⟨?_, hx_n1⟩
  by_contra hxI
  exact hx_not_diff ⟨hx_n, hxI⟩

private noncomputable def limitCofinalSeq {α : Omega1Iio} (h0 : α.1 ≠ 0)
    (hnosucc : ¬ ∃ β₀ : Ordinal.{0}, α.1 = Order.succ β₀) :
    ℕ → { β : Omega1Iio // β < α } :=
  have : Countable { β : Omega1Iio // β < α } := countable_subtype_lt
  have : Nonempty { β : Omega1Iio // β < α } :=
    ⟨⟨⟨0, (pos_iff_ne_zero.mpr h0).trans α.2⟩, pos_iff_ne_zero.mpr h0⟩⟩
  let e : ℕ → { β : Omega1Iio // β < α } :=
    (exists_surjective_nat { β : Omega1Iio // β < α }).choose
  Nat.rec (e 0) fun n prev_γ =>
    let m : Ordinal.{0} := max prev_γ.1.1 (e (n + 1)).1.1
    have hm_lt : m < α.1 := max_lt prev_γ.2 (e (n + 1)).2
    have hsucc_lt : Order.succ m < α.1 :=
      lt_of_le_of_ne (Order.succ_le_of_lt hm_lt) (fun heq => hnosucc ⟨m, heq.symm⟩)
    ⟨⟨Order.succ m, hsucc_lt.trans α.2⟩, hsucc_lt⟩

private lemma limitCofinalSeq_strictMono {α : Omega1Iio} (h0 : α.1 ≠ 0)
    (hnosucc : ¬ ∃ β₀ : Ordinal.{0}, α.1 = Order.succ β₀) :
    StrictMono (limitCofinalSeq h0 hnosucc) := by
  classical
  refine strictMono_nat_of_lt_succ fun n => ?_
  change (limitCofinalSeq h0 hnosucc n).1.1 < Order.succ _
  exact (le_max_left _ _).trans_lt (Order.lt_succ _)

private lemma limitCofinalSeq_cofinal {α : Omega1Iio} (h0 : α.1 ≠ 0)
    (hnosucc : ¬ ∃ β₀ : Ordinal.{0}, α.1 = Order.succ β₀) :
    ∀ β : { β : Omega1Iio // β < α }, ∃ m : ℕ, β < limitCofinalSeq h0 hnosucc m := by
  classical
  have : Countable { β : Omega1Iio // β < α } := countable_subtype_lt
  have : Nonempty { β : Omega1Iio // β < α } :=
    ⟨⟨⟨0, (pos_iff_ne_zero.mpr h0).trans α.2⟩, pos_iff_ne_zero.mpr h0⟩⟩
  have he : Function.Surjective (exists_surjective_nat { β : Omega1Iio // β < α }).choose :=
    (exists_surjective_nat { β : Omega1Iio // β < α }).choose_spec
  intro β
  obtain ⟨k, hk⟩ := he β
  rw [← hk]
  cases k with
  | zero =>
    refine ⟨1, ?_⟩
    exact limitCofinalSeq_strictMono h0 hnosucc Nat.zero_lt_one
  | succ k =>
    refine ⟨k + 1, ?_⟩
    change ((exists_surjective_nat { β : Omega1Iio // β < α }).choose (k + 1)).1.1 < Order.succ _
    exact (le_max_right _ _).trans_lt (Order.lt_succ _)

private noncomputable def limitDiagSeq {α : Omega1Iio}
    (prev : ∀ β : Omega1Iio, β < α → Set ℕ) (hgood : GoodPrefix α prev)
    (γ : ℕ → { β : Omega1Iio // β < α }) (hγ_mono : StrictMono γ) : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix fun n rec =>
    let used : Finset ℕ := (Finset.univ : Finset (Fin n)).image fun j => rec j.1 j.2
    ((limit_diag_infinite prev hgood γ hγ_mono n).exists_notMem_finset used).choose

private lemma limitDiagSeq_spec {α : Omega1Iio}
    (prev : ∀ β : Omega1Iio, β < α → Set ℕ) (hgood : GoodPrefix α prev)
    (γ : ℕ → { β : Omega1Iio // β < α }) (hγ_mono : StrictMono γ) (n : ℕ) :
    limitDiagSeq prev hgood γ hγ_mono n ∈
        ((⋂ j ∈ Finset.range (n + 1), prev (γ j).1 (γ j).2) \
          prev (γ (n + 1)).1 (γ (n + 1)).2) ∧
      limitDiagSeq prev hgood γ hγ_mono n ∉
        ((Finset.univ : Finset (Fin n)).image fun j =>
          limitDiagSeq prev hgood γ hγ_mono j.1) := by
  classical
  have hdef : limitDiagSeq prev hgood γ hγ_mono n =
      ((limit_diag_infinite prev hgood γ hγ_mono n).exists_notMem_finset
        ((Finset.univ : Finset (Fin n)).image fun j =>
          limitDiagSeq prev hgood γ hγ_mono j.1)).choose := by
    simpa [limitDiagSeq] using WellFounded.fix_eq Nat.lt_wfRel.wf
      (fun n rec =>
        ((limit_diag_infinite prev hgood γ hγ_mono n).exists_notMem_finset
          ((Finset.univ : Finset (Fin n)).image fun j => rec j.1 j.2)).choose) n
  have hspec :=
    ((limit_diag_infinite prev hgood γ hγ_mono n).exists_notMem_finset
      ((Finset.univ : Finset (Fin n)).image fun j =>
        limitDiagSeq prev hgood γ hγ_mono j.1)).choose_spec
  rw [hdef]
  exact hspec

private lemma limitDiagSeq_injective {α : Omega1Iio}
    (prev : ∀ β : Omega1Iio, β < α → Set ℕ) (hgood : GoodPrefix α prev)
    (γ : ℕ → { β : Omega1Iio // β < α }) (hγ_mono : StrictMono γ) :
    Function.Injective (limitDiagSeq prev hgood γ hγ_mono) := by
  classical
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have hnot := (limitDiagSeq_spec prev hgood γ hγ_mono j).2
    apply hnot
    exact Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, hij⟩
  · exact heq
  · exfalso
    have hnot := (limitDiagSeq_spec prev hgood γ hγ_mono i).2
    apply hnot
    exact Finset.mem_image.mpr ⟨⟨j, hgt⟩, Finset.mem_univ _, hij.symm⟩

private noncomputable def chainStep (α : Omega1Iio)
    (prev : ∀ β : Omega1Iio, β < α → Set ℕ) : Set ℕ := by
  classical
  exact if hgood : GoodPrefix α prev then
    if h0 : α.1 = 0 then
      Set.univ
    else if hsucc : ∃ β₀ : Ordinal.{0}, α.1 = Order.succ β₀ then
      let β₀ := hsucc.choose
      have hβ₀_lt : β₀ < α.1 := hsucc.choose_spec ▸ Order.lt_succ β₀
      let S := prev ⟨β₀, hβ₀_lt.trans α.2⟩ hβ₀_lt
      { n : ℕ | ∃ k : ℕ, n = Nat.nth (· ∈ S) (2 * k) }
    else
      Set.range (limitDiagSeq prev hgood (limitCofinalSeq h0 hsucc)
        (limitCofinalSeq_strictMono h0 hsucc))
  else
    Set.univ

private lemma omega1Wf : WellFounded (· < · : Omega1Iio → Omega1Iio → Prop) :=
  InvImage.wf Subtype.val wellFounded_lt

private noncomputable def omega1SubsetChain : Omega1Iio → Set ℕ :=
  WellFounded.fix omega1Wf chainStep

private lemma omega1SubsetChain_spec :
    ∀ α : Omega1Iio, (omega1SubsetChain α).Infinite ∧
      ∀ β : Omega1Iio, β < α →
        (omega1SubsetChain α \ omega1SubsetChain β).Finite ∧
        (omega1SubsetChain β \ omega1SubsetChain α).Infinite := by
  classical
  intro α
  induction α using WellFounded.induction omega1Wf with
  | h α ih =>
    have hfix : omega1SubsetChain α = chainStep α (fun β _ => omega1SubsetChain β) :=
      WellFounded.fix_eq _ chainStep α
    have hgood : GoodPrefix α (fun β _ => omega1SubsetChain β) := fun β hβ =>
      ⟨(ih β hβ).1, fun γ _ hγβ => (ih β hβ).2 γ hγβ⟩
    rw [hfix]
    dsimp [chainStep]
    simp only [hgood, ↓reduceDIte]
    by_cases h0 : α.1 = 0
    · simp only [h0, ↓reduceDIte]
      refine ⟨Set.infinite_univ, fun β hβ => ?_⟩
      exfalso
      have hlt : β.1 < (0 : Ordinal.{0}) := h0 ▸ hβ
      exact not_lt_zero hlt
    · simp only [h0, ↓reduceDIte]
      by_cases hsucc : ∃ β₀ : Ordinal.{0}, α.1 = Order.succ β₀
      · simp only [hsucc, ↓reduceDIte]
        let β₀ := hsucc.choose
        have hβ₀_eq : α.1 = Order.succ β₀ := hsucc.choose_spec
        have hβ₀_lt : β₀ < α.1 := hβ₀_eq ▸ Order.lt_succ β₀
        let β : Omega1Iio := ⟨β₀, hβ₀_lt.trans α.2⟩
        let S : Set ℕ := omega1SubsetChain β
        have hS_inf : S.Infinite := (hgood β hβ₀_lt).1
        let A_α : Set ℕ := { n : ℕ | ∃ k : ℕ, n = Nat.nth (· ∈ S) (2 * k) }
        have hnth_mono : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hS_inf
        have hA_sub_S : A_α ⊆ S := by
          rintro n ⟨k, rfl⟩
          exact Nat.nth_mem_of_infinite hS_inf (2 * k)
        have hA_inf : A_α.Infinite := by
          have hinj : Function.Injective (fun k : ℕ => Nat.nth (· ∈ S) (2 * k)) := fun k₁ k₂ h => by
            have := hnth_mono.injective h
            omega
          exact (Set.infinite_range_of_injective hinj).mono (by
            rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
        have hS_diff_inf : (S \ A_α).Infinite := by
          have hinj : Function.Injective (fun k : ℕ => Nat.nth (· ∈ S) (2 * k + 1)) :=
            fun k₁ k₂ h => by
              have := hnth_mono.injective h
              omega
          refine (Set.infinite_range_of_injective hinj).mono ?_
          rintro _ ⟨k, rfl⟩
          refine ⟨Nat.nth_mem_of_infinite hS_inf (2 * k + 1), ?_⟩
          rintro ⟨j, hj⟩
          have heq := hnth_mono.injective hj
          omega
        refine ⟨hA_inf, fun γ hγ => ?_⟩
        have hγ_le_β : γ ≤ β := by
          have h1 : γ.1 < Order.succ β₀ := hβ₀_eq ▸ hγ
          exact Subtype.coe_le_coe.mp (Order.lt_succ_iff.mp h1)
        rcases lt_or_eq_of_le hγ_le_β with hγ_lt | rfl
        · have hSγ := (ih β hβ₀_lt).2 γ hγ_lt
          refine ⟨hSγ.1.subset ?_, (hS_diff_inf.sdiff hSγ.1).mono ?_⟩
          · intro x hx
            exact ⟨hA_sub_S hx.1, hx.2⟩
          · rintro x ⟨⟨hxS, hxA⟩, hxnot⟩
            refine ⟨?_, hxA⟩
            by_contra hxγ
            exact hxnot ⟨hxS, hxγ⟩
        · refine ⟨?_, hS_diff_inf⟩
          rw [Set.sdiff_eq_empty.mpr hA_sub_S]
          exact Set.finite_empty
      · simp only [hsucc, ↓reduceDIte]
        let γ := limitCofinalSeq h0 hsucc
        have hγ_mono := limitCofinalSeq_strictMono h0 hsucc
        let x := limitDiagSeq (fun β _ => omega1SubsetChain β) hgood γ hγ_mono
        have hx_inj := limitDiagSeq_injective (fun β _ => omega1SubsetChain β) hgood γ hγ_mono
        have hx_spec := limitDiagSeq_spec (fun β _ => omega1SubsetChain β) hgood γ hγ_mono
        refine ⟨Set.infinite_range_of_injective hx_inj, fun δ hδ => ?_⟩
        obtain ⟨m, hm⟩ := limitCofinalSeq_cofinal h0 hsucc ⟨δ, hδ⟩
        have hδ_lt_γm : δ < (γ m).1 := hm
        have hA_diff_γm : (Set.range x \ omega1SubsetChain (γ m).1).Finite := by
          refine ((Finset.range m).finite_toSet.image x).subset ?_
          rintro _ ⟨⟨n, rfl⟩, hxnot⟩
          refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
          by_contra hge
          have hmn : m ≤ n := Nat.le_of_not_lt hge
          have hx_in : x n ∈ omega1SubsetChain (γ m).1 := by
            have hmem := (hx_spec n).1.1
            simp only [Set.mem_iInter, Finset.mem_range] at hmem
            exact hmem m (Nat.lt_succ_of_le hmn)
          exact hxnot hx_in
        have hγm_diff_A : (omega1SubsetChain (γ m).1 \ Set.range x).Infinite := by
          have hstep_inf : (omega1SubsetChain (γ m).1 \ omega1SubsetChain (γ (m + 1)).1).Infinite :=
            ((ih (γ (m + 1)).1 (γ (m + 1)).2).2 (γ m).1 (hγ_mono (Nat.lt_succ_self m))).2
          have hinter_fin :
              (Set.range x ∩
                (omega1SubsetChain (γ m).1 \ omega1SubsetChain (γ (m + 1)).1)).Finite := by
            refine ((Finset.range (m + 1)).finite_toSet.image x).subset ?_
            rintro _ ⟨⟨n, rfl⟩, _, hxnot⟩
            refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
            by_contra hge
            have hmn : m + 1 ≤ n := Nat.le_of_not_lt hge
            have hx_in : x n ∈ omega1SubsetChain (γ (m + 1)).1 := by
              have hmem := (hx_spec n).1.1
              simp only [Set.mem_iInter, Finset.mem_range] at hmem
              exact hmem (m + 1) (Nat.lt_succ_of_le hmn)
            exact hxnot hx_in
          refine (hstep_inf.sdiff hinter_fin).mono ?_
          rintro y ⟨⟨hy1, hy2⟩, hynot⟩
          refine ⟨hy1, ?_⟩
          intro hyA
          exact hynot ⟨hyA, hy1, hy2⟩
        have hγmδ := (ih (γ m).1 (γ m).2).2 δ hδ_lt_γm
        refine ⟨(hA_diff_γm.union hγmδ.1).subset ?_, (hγm_diff_A.sdiff hγmδ.1).mono ?_⟩
        · intro y ⟨hyA, hyδ⟩
          by_cases hyγ : y ∈ omega1SubsetChain (γ m).1
          · right; exact ⟨hyγ, hyδ⟩
          · left; exact ⟨hyA, hyγ⟩
        · rintro y ⟨⟨hyγ, hyA⟩, hynot⟩
          refine ⟨?_, hyA⟩
          by_contra hyδ
          exact hynot ⟨hyγ, hyδ⟩

end Omega1Chain

/-- **Lemma 4.1** (`lem:omega1-chain`): The quotient Boolean algebra `𝒫(ℕ)/fin` (`PowNatModFin`)
contains a strictly increasing chain of order type `ω₁`. -/
theorem omega1_chain_powNatModFin :
    ∃ c : Set.Iio (Cardinal.aleph.{0} 1).ord → PowNatModFin, StrictMono c := by
  let c : Set.Iio (Cardinal.aleph.{0} 1).ord → PowNatModFin := fun α =>
    (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (omega1SubsetChain α)ᶜ
  refine ⟨c, fun α β hαβ => ?_⟩
  have hspec := (omega1SubsetChain_spec β).2 α hαβ
  have hle : c α ≤ c β := by
    change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (omega1SubsetChain α)ᶜ ≤
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (omega1SubsetChain β)ᶜ
    rw [Order.Ideal.mkBooleanQuotient_le_iff, Order.Ideal.mem_finiteIdeal_iff]
    refine hspec.1.subset ?_
    rintro x ⟨hxα, hxβ⟩
    exact ⟨by simpa using hxβ, by simpa using hxα⟩
  have hne : c α ≠ c β := by
    intro heq
    change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (omega1SubsetChain α)ᶜ =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (omega1SubsetChain β)ᶜ at heq
    rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff] at heq
    refine hspec.2 (heq.subset ?_)
    rintro x ⟨hxα, hxβ⟩
    exact Set.mem_symmDiff.mpr (Or.inr ⟨by simpa using hxβ, by simpa using hxα⟩)
  exact lt_of_le_of_ne hle hne

/-! ### 2. Theorem 1.1: Non-Isomorphism for `Aut(ℳ)` and `MPAut(ℳ)` -/

private lemma no_mulEquiv_to_nearPerm {H : Subgroup (PowNatModFin ≃o PowNatModFin)}
    {hvarH : ∀ f : H, ∃ v, IsVar f.1 v} (hlmH : IsLocallyMoving H hvarH)
    (hexH : ∀ a : PowNatModFin, ∃ f : H, var f.1 (hvarH f) = a)
    {G : Subgroup (LebesgueMeasureAlgebra ≃o LebesgueMeasureAlgebra)}
    {hvarG : ∀ g : G, ∃ v, IsVar g.1 v} (hlmG : IsLocallyMoving G hvarG) :
    IsEmpty (G ≃* H) := by
  refine ⟨fun Φ => ?_⟩
  let Ψ : H ≃* G := Φ.symm
  classical
  let f : PowNatModFin → H := fun a => (hexH a).choose
  have hf_var : ∀ a : PowNatModFin, var (f a).1 (hvarH (f a)) = a := fun a => (hexH a).choose_spec
  let Θ : PowNatModFin → LebesgueMeasureAlgebra := fun a => var (Ψ (f a)).1 (hvarG (Ψ (f a)))
  have hΘ_iff : ∀ a b : PowNatModFin, a ≤ b ↔ Θ a ≤ Θ b := fun a b => by
    calc
      a ≤ b ↔ var (f a).1 (hvarH (f a)) ≤ var (f b).1 (hvarH (f b)) := by
        rw [hf_var a, hf_var b]
      _ ↔ phiLe (f a) (f b) := (phiLe_iff_var_le hlmH (f a) (f b)).symm
      _ ↔ phiLe (Ψ (f a)) (Ψ (f b)) := (phiLe_map_iff Ψ (f a) (f b)).symm
      _ ↔ Θ a ≤ Θ b := phiLe_iff_var_le hlmG (Ψ (f a)) (Ψ (f b))
  have hΘ_strict : StrictMono Θ := by
    intro a b hab
    refine lt_of_le_of_ne ((hΘ_iff a b).mp hab.le) ?_
    intro heq
    have hba : b ≤ a := (hΘ_iff b a).mpr heq.ge
    exact hab.not_ge hba
  obtain ⟨c, hc⟩ := omega1_chain_powNatModFin
  exact no_omega1_chain_lebesgue ⟨Θ ∘ c, hΘ_strict.comp hc⟩

private lemma exists_var_eq_TωStar (a : PowNatModFin) :
    ∃ f : TωStar, var f.1 (exists_isVar_TωStar f) = a := by
  by_cases ha0 : a = ⊥
  · refine ⟨1, ?_⟩
    rw [ha0]
    exact (isVar_var (1 : TωStar).1 (exists_isVar_TωStar 1)).eq_one_iff.mp rfl
  · obtain ⟨h, _, _, _, hvar, _, _⟩ := prop23b_SωStar ha0 1 le_rfl
    exact ⟨⟨h.1, SωStar_le_TωStar h.2⟩, hvar⟩

private lemma exists_var_eq_SωStar (a : PowNatModFin) :
    ∃ f : SωStar, var f.1 (exists_isVar_SωStar f) = a := by
  by_cases ha0 : a = ⊥
  · refine ⟨1, ?_⟩
    rw [ha0]
    exact (isVar_var (1 : SωStar).1 (exists_isVar_SωStar 1)).eq_one_iff.mp rfl
  · obtain ⟨h, _, _, _, hvar, _, _⟩ := prop23b_SωStar ha0 1 le_rfl
    exact ⟨h, hvar⟩

/-- **Theorem 1.1** (`thm:main-intro`): Neither `Aut(ℳ)` nor `MPAut(ℳ)` is isomorphic, as an
abstract group, to `T_ω^*` or to `S_ω^*`. -/
theorem main_intro :
    IsEmpty (AutMeasureAlgebra ≃* TωStar) ∧
    IsEmpty (AutMeasureAlgebra ≃* SωStar) ∧
    IsEmpty (MPAutMeasureAlgebra ≃* TωStar) ∧
    IsEmpty (MPAutMeasureAlgebra ≃* SωStar) := by
  have hAutT : IsEmpty (AutMeasureAlgebra ≃* TωStar) := by
    have he := no_mulEquiv_to_nearPerm
      isLocallyMoving_TωStar exists_var_eq_TωStar isLocallyMoving_Aut
    exact ⟨fun Φ => he.false (Subgroup.topEquiv.trans Φ)⟩
  have hAutS : IsEmpty (AutMeasureAlgebra ≃* SωStar) := by
    have he := no_mulEquiv_to_nearPerm
      isLocallyMoving_SωStar exists_var_eq_SωStar isLocallyMoving_Aut
    exact ⟨fun Φ => he.false (Subgroup.topEquiv.trans Φ)⟩
  have hMPAutT : IsEmpty (MPAutMeasureAlgebra ≃* TωStar) :=
    no_mulEquiv_to_nearPerm isLocallyMoving_TωStar exists_var_eq_TωStar isLocallyMoving_MPAut
  have hMPAutS : IsEmpty (MPAutMeasureAlgebra ≃* SωStar) :=
    no_mulEquiv_to_nearPerm isLocallyMoving_SωStar exists_var_eq_SωStar isLocallyMoving_MPAut
  exact ⟨hAutT, hAutS, hMPAutT, hMPAutS⟩

/-! ### 3. Theorem 4.2: Generalization via Rubin's Reconstruction Theorem -/

/-- **Theorem 4.2** (`thm:rubin-generalization`): Let `ℬ` be a complete atomless Boolean algebra
with no strictly increasing `ω₁`-chain, and let `G ≤ Aut(ℬ)` be locally moving. Then `G` is
isomorphic to neither `T_ω^*` nor `S_ω^*`. -/
theorem rubin_generalization {B : Type*} [CompleteBooleanAlgebra B]
    [BooleanAlgebra.IsAtomless B]
    (hno : ¬ ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → B, StrictMono f)
    {G : Subgroup (B ≃o B)} (hlm : IsLocallyMovingComplete G) :
    IsEmpty (G ≃* TωStar) ∧ IsEmpty (G ≃* SωStar) := by
  have hof : StrictMono (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin) :=
    (OrderHomClass.monotone
      (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin)).strictMono_of_injective
      (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem (B := PowNatModFin)).1
  obtain ⟨c, hc⟩ := omega1_chain_powNatModFin
  refine Or.elim (Classical.em (∃ a : B, IsAtom a))
    (fun ⟨_, ha⟩ => False.elim (BooleanAlgebra.IsAtomless.not_isAtom ha))
    fun _ => ?_
  refine ⟨⟨fun Φ => ?_⟩, ⟨fun Φ => ?_⟩⟩
  · let e : B ≃o PowNatModFinCompletion :=
      rubinOrderIso hlm isLocallyMovingComplete_TωStarHat (Φ.trans TωStarMulEquivHat)
    exact hno ⟨fun α => e.symm (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin (c α)),
      e.symm.strictMono.comp (hof.comp hc)⟩
  · let e : B ≃o PowNatModFinCompletion :=
      rubinOrderIso hlm isLocallyMovingComplete_SωStarHat (Φ.trans SωStarMulEquivHat)
    exact hno ⟨fun α => e.symm (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin (c α)),
      e.symm.strictMono.comp (hof.comp hc)⟩

/-! ### 4. Unconditional Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `rubin_generalization`: `(LebesgueMeasureAlgebra, MPAutMeasureAlgebra)`
and `(LebesgueMeasureAlgebra, ⊤ ≤ AutMeasureAlgebra)` unconditionally satisfy all hypotheses of
Theorem 4.2. -/
theorem witness_lebesgue_MPAut_satisfies_rubin :
    ∃ (_ : CompleteBooleanAlgebra LebesgueMeasureAlgebra)
      (_ : BooleanAlgebra.IsAtomless LebesgueMeasureAlgebra),
      (¬ ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → LebesgueMeasureAlgebra, StrictMono f) ∧
      @IsLocallyMovingComplete LebesgueMeasureAlgebra
        MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure MPAutMeasureAlgebra ∧
      @IsLocallyMovingComplete LebesgueMeasureAlgebra
        MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure
        (⊤ : Subgroup AutMeasureAlgebra) :=
  ⟨MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure, inferInstance,
    no_omega1_chain_lebesgue, isLocallyMovingComplete_MPAut, isLocallyMovingComplete_Aut⟩

/-- Non-vacuity witness showing all four automorphism groups `Aut(ℳ)`, `MPAut(ℳ)`, `T_ω^*`, and
`S_ω^*` are nontrivial. -/
theorem witness_nontrivial_groups :
    (∃ f : AutMeasureAlgebra, f ≠ 1) ∧
    (∃ f : MPAutMeasureAlgebra, f ≠ 1) ∧
    (∃ f : TωStar, f ≠ 1) ∧
    (∃ f : SωStar, f ≠ 1) := by
  obtain ⟨hM, _, _, _, _, _, hMne⟩ := prop23b_MPAut (a := ⊤) top_ne_bot 1 le_rfl
  rw [pow_one] at hMne
  have hAne : hM.1 ≠ 1 := fun h => hMne (Subtype.ext h)
  have hpow_ne : (⊤ : PowNatModFin) ≠ ⊥ := by
    intro h
    change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient Set.univ =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅ at h
    rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
      Set.symmDiff_def, Set.empty_sdiff, Set.union_empty, Set.sdiff_empty] at h
    exact Set.infinite_univ h
  obtain ⟨hS, _, _, _, _, _, hSne⟩ := prop23b_SωStar hpow_ne 1 le_rfl
  rw [pow_one] at hSne
  let hT : TωStar := ⟨hS.1, SωStar_le_TωStar hS.2⟩
  have hTne : hT ≠ 1 := fun h => hSne (Subtype.ext (by
    have h1 : hS.1 = (1 : TωStar).1 := congrArg Subtype.val h
    rwa [Subgroup.coe_one, ← Subgroup.coe_one SωStar] at h1))
  exact ⟨⟨hM.1, hAne⟩, ⟨hM, hMne⟩, ⟨hT, hTne⟩, ⟨hS, hSne⟩⟩

end Papers.arxiv_math_0312472
