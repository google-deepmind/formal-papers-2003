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
public import PaperLib.Order.BooleanAlgebra.Sikorski
public import PaperLib.Order.BooleanAlgebra.FreeAtomless

import Mathlib.Data.Nat.Nth

/-!
# Near Permutations, Supports in `𝒫(ℕ)/fin`, and Boolean Completion

This module proves Lemma 2.2 (`near_permutation_support`), Proposition 2.3 for `T_ω^*` and
`S_ω^*`, and Theorem 3.3 / Corollary 3.4 for `T_ω^*` and `S_ω^*`. It also constructs the
Dedekind–MacNeille completion `PowNatModFinCompletion` (`BooleanAlgebra.NormalIdeal PowNatModFin`)
together with the extended locally moving groups `TωStarHat` and `SωStarHat` used in Theorem 4.2.
-/

public section

namespace Papers.arxiv_math_0312472

/-! ### 1. Infinite Independent Sets in Bounded-Degree Partial-Bijection Graphs -/

section GraphIndependentSet

/-- Given a finite family of partial bijections `p : Fin m → PartialEquiv ℕ ℕ` and an infinite
subset `S ⊆ ⋂ i, (p i).source` on which every `p i` has no fixed points, there exists an infinite
subset `B ⊆ S` such that `p i '' B` is disjoint from `B` for every `i`. -/
theorem exists_infinite_independent_subset {m : ℕ} (p : Fin m → PartialEquiv ℕ ℕ)
    {S : Set ℕ} (hS : S.Infinite) (hD : ∀ i, S ⊆ (p i).source)
    (hmove : ∀ i, ∀ x ∈ S, p i x ≠ x) :
    ∃ B : Set ℕ, B ⊆ S ∧ B.Infinite ∧ ∀ i, Disjoint (p i '' B) B := by
  classical
  let bad : ℕ → Finset ℕ := fun x =>
    insert x ((Finset.univ.image (fun i => p i x)) ∪
      (Finset.univ.image (fun i => (p i).symm x)))
  have hstep : ∀ T : Finset ℕ, ∃ y, y ∈ S \ (T : Set ℕ) := fun T =>
    (hS.sdiff T.finite_toSet).nonempty
  let seq : ℕ → ℕ := Nat.lt_wfRel.wf.fix fun n rec =>
    Nat.find (hstep (Finset.biUnion Finset.univ fun k : Fin n => bad (rec k.1 k.2)))
  have hseq_spec : ∀ n : ℕ, seq n ∈ S ∧
      ∀ k : ℕ, k < n → seq n ∉ bad (seq k) := by
    intro n
    have hdef : seq n = Nat.find (hstep (Finset.biUnion Finset.univ
        fun k : Fin n => bad (seq k.1))) := by
      simpa [seq] using WellFounded.fix_eq Nat.lt_wfRel.wf
        (fun n rec => Nat.find (hstep (Finset.biUnion Finset.univ
          fun k : Fin n => bad (rec k.1 k.2)))) n
    have hmem := Nat.find_spec (hstep (Finset.biUnion Finset.univ
      fun k : Fin n => bad (seq k.1)))
    rw [← hdef] at hmem
    refine ⟨hmem.1, fun k hkn hbad => hmem.2 ?_⟩
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ, Finset.mem_coe,
      exists_true_left]
    exact ⟨⟨k, hkn⟩, hbad⟩
  have hinj : Function.Injective seq := by
    intro k n hkn
    rcases lt_trichotomy k n with hlt | heq | hgt
    · exfalso
      have := (hseq_spec n).2 k hlt
      rw [← hkn] at this
      exact this (Finset.mem_insert_self _ _)
    · exact heq
    · exfalso
      have := (hseq_spec k).2 n hgt
      rw [hkn] at this
      exact this (Finset.mem_insert_self _ _)
  refine ⟨Set.range seq, ?_, Set.infinite_range_of_injective hinj, fun i => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hseq_spec n).1
  · rw [Set.disjoint_left]
    rintro y ⟨x, ⟨k, rfl⟩, rfl⟩ ⟨n, hkn⟩
    rcases lt_trichotomy k n with hlt | heq | hgt
    · have hnbad := (hseq_spec n).2 k hlt
      apply hnbad
      rw [hkn]
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · subst heq
      exact hmove i (seq k) (hseq_spec k).1 hkn.symm
    · have hkbad := (hseq_spec k).2 n hgt
      apply hkbad
      have hsymm : (p i).symm (seq n) = seq k := by
        rw [hkn]
        exact (p i).left_inv (hD i (hseq_spec k).1)
      rw [← hsymm]
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

end GraphIndependentSet

/-! ### 2. Lemma 2.2: Supports of Near Permutations -/

section Lemma22

/-- **Lemma 2.2** (`lem:near-permutation-support`): For any near permutation
`p : PartialEquiv ℕ ℕ` (`hp : Set.IsAlmostPermutation p`), with
`E_p = {n ∈ p.source | p n ≠ n}` and `F_p = {n ∈ p.source | p n = n}`,
`var(f_p) = [E_p]` and `fix(f_p) = [F_p]` in `𝒫(ℕ)/fin`. -/
theorem near_permutation_support {p : PartialEquiv ℕ ℕ} (hp : Set.IsAlmostPermutation p) :
    let E_p : Set ℕ := { n ∈ p.source | p n ≠ n }
    let F_p : Set ℕ := { n ∈ p.source | p n = n }
    IsVar (Order.Ideal.almostPermAut hp) ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient E_p) ∧
    IsFix (Order.Ideal.almostPermAut hp) ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient F_p) := by
  intro E_p F_p
  have hvar : IsVar (Order.Ideal.almostPermAut hp)
      ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient E_p) := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · induction q using Order.Ideal.BooleanQuotient.ind with
      | _ A =>
        rw [Set.mem_ofPred_eq, Order.Ideal.almostPermAut_mk] at hq
        change ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (p '' A ∩ A)) =
          (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅ at hq
        rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
          ← Set.bot_eq_empty, symmDiff_bot] at hq
        have hAF : (A ∩ F_p).Finite := hq.subset fun x ⟨hxA, hxsrc, hpx⟩ =>
          ⟨⟨x, hxA, hpx⟩, hxA⟩
        change (A \ E_p).Finite
        have hsub : A \ E_p ⊆ (p.source)ᶜ ∪ (A ∩ F_p) := by
          intro x ⟨hxA, hxE⟩
          by_cases hxsrc : x ∈ p.source
          · right
            refine ⟨hxA, hxsrc, ?_⟩
            by_contra hne
            exact hxE ⟨hxsrc, hne⟩
          · left; exact hxsrc
        exact (hp.1.union hAF).subset hsub
    · induction q using Order.Ideal.BooleanQuotient.ind with
      | _ C =>
        by_contra hnot
        have hinf : (E_p \ C).Infinite := hnot
        have hD : ∀ _ : Fin 1, E_p \ C ⊆ p.source := fun _ x hx => hx.1.1
        have hmove : ∀ _ : Fin 1, ∀ x ∈ E_p \ C, p x ≠ x := fun _ x hx => hx.1.2
        obtain ⟨B, hBC, hBinf, hBdisj⟩ :=
          exists_infinite_independent_subset (fun _ : Fin 1 => p) hinf hD hmove
        have hBmem : (Order.Ideal.almostPermAut hp)
            ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B) ⊓
            ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B) = ⊥ := by
          rw [Order.Ideal.almostPermAut_mk]
          change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (p '' B ∩ B) =
            (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅
          rw [(hBdisj 0).inter_eq]
        have hB_le : (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B ≤
            (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient C := hq hBmem
        change (B \ C).Finite at hB_le
        have hBC' : B \ C = B := (Set.disjoint_left.mpr fun x hx => (hBC hx).2).sdiff_eq_left
        rw [hBC'] at hB_le
        exact hBinf hB_le
  refine ⟨hvar, ?_⟩
  have hcompl : ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient E_p)ᶜ =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient F_p := by
    change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient E_pᶜ =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient F_p
    rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff, Set.symmDiff_def,
      Set.finite_union]
    refine ⟨hp.1.subset fun x ⟨hxE, hxF⟩ => ?_, Set.finite_empty.subset fun x ⟨hxF, hxE⟩ => ?_⟩
    · intro hxsrc
      by_cases hpx : p x = x
      · exact hxF ⟨hxsrc, hpx⟩
      · exact hxE ⟨hxsrc, hpx⟩
    · exact hxE (fun h => h.2 hxF.2)
  rw [← hcompl]
  exact hvar.isFix_compl

theorem exists_isVar_TωStar (f : TωStar) : ∃ v, IsVar f.1 v := by
  have h2 := mem_TωStar_iff.mp f.2
  rcases h2 with ⟨p, hp, hpeq⟩
  rw [← hpeq]
  exact ⟨_, (near_permutation_support hp).1⟩

theorem exists_isVar_SωStar (f : SωStar) : ∃ v, IsVar f.1 v :=
  exists_isVar_TωStar ⟨f.1, SωStar_le_TωStar f.2⟩

/-! ### 3. Proposition 2.3 and Theorem 3.3 / Corollary 3.4 for `T_ω^*` and `S_ω^*` -/

/-- **Proposition 2.3(a)** for `T_ω^*`. -/
theorem prop23a_TωStar {m : ℕ} (g : Fin m → TωStar) {a : PowNatModFin} (ha0 : a ≠ ⊥)
    (ha : ∀ i, a ≤ var (g i).1 (exists_isVar_TωStar (g i))) :
    ∃ b : PowNatModFin, b ≠ ⊥ ∧ b ≤ a ∧ ∀ i, b ⊓ (g i).1 b = ⊥ :=
  IsVar.exists_disjoint_of_le_fin (fun i => isVar_var (g i).1 (exists_isVar_TωStar (g i))) ha0 ha

/-- **Proposition 2.3(a)** for `S_ω^*`. -/
theorem prop23a_SωStar {m : ℕ} (g : Fin m → SωStar) {a : PowNatModFin} (ha0 : a ≠ ⊥)
    (ha : ∀ i, a ≤ var (g i).1 (exists_isVar_SωStar (g i))) :
    ∃ b : PowNatModFin, b ≠ ⊥ ∧ b ≤ a ∧ ∀ i, b ⊓ (g i).1 b = ⊥ :=
  IsVar.exists_disjoint_of_le_fin (fun i => isVar_var (g i).1 (exists_isVar_SωStar (g i))) ha0 ha

/-- **Proposition 2.3(b)** for `S_ω^*` (and hence `T_ω^*`): for every `⊥ ≠ a : 𝒫(ℕ)/fin` and
`n ≥ 1`, there exist `h ∈ S_ω^*` and `⊥ ≠ c ≤ a` with `var(h) = a` and `c, h(c), ..., h^n(c)`
pairwise disjoint (hence `h ^ n ≠ 1`). -/
theorem prop23b_SωStar {a : PowNatModFin} (ha0 : a ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) :
    ∃ h : SωStar, ∃ c : PowNatModFin, c ≠ ⊥ ∧ c ≤ a ∧
      var h.1 (exists_isVar_SωStar h) = a ∧
      Pairwise (fun i j : Fin (n + 1) => (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) ∧
      h ^ n ≠ 1 := by
  classical
  induction a using Order.Ideal.BooleanQuotient.ind with
  | _ A =>
    have hAinf : A.Infinite := by
      intro hfin
      apply ha0
      change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅
      rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
        ← Set.bot_eq_empty, symmDiff_bot]
      exact hfin
    let enumA : ℕ → A := fun k => ⟨Nat.nth (· ∈ A) k, Nat.nth_mem_of_infinite hAinf k⟩
    have henumA_inj : Function.Injective enumA := fun k₁ k₂ h =>
      Nat.nth_injective hAinf (congrArg Subtype.val h)
    have henumA_surj : Function.Surjective enumA := fun ⟨x, hx⟩ =>
      ⟨Nat.count (· ∈ A) x, Subtype.ext (Nat.nth_count hx)⟩
    let φ : ℤ ≃ A := Equiv.intEquivNat.trans (Equiv.ofBijective enumA ⟨henumA_inj, henumA_surj⟩)
    let e : Equiv.Perm ℕ :=
      { toFun := fun x => if hx : x ∈ A then (φ (φ.symm ⟨x, hx⟩ + 1)).1 else x
        invFun := fun x => if hx : x ∈ A then (φ (φ.symm ⟨x, hx⟩ - 1)).1 else x
        left_inv := fun x => by
          by_cases hx : x ∈ A
          · simp only [hx, ↓reduceDIte]
            have hmem : (φ (φ.symm ⟨x, hx⟩ + 1)).1 ∈ A := (φ _).2
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              add_sub_cancel_right, Equiv.apply_symm_apply]
          · simp [hx]
        right_inv := fun x => by
          by_cases hx : x ∈ A
          · simp only [hx, ↓reduceDIte]
            have hmem : (φ (φ.symm ⟨x, hx⟩ - 1)).1 ∈ A := (φ _).2
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              sub_add_cancel, Equiv.apply_symm_apply]
          · simp [hx] }
    have he_pow : ∀ j : ℕ, ∀ z : ℤ, (e ^ j) (φ z).1 = (φ (z + j)).1 := by
      intro j
      induction j with
      | zero => intro z; simp
      | succ j ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, ih z]
        have hmem : (φ (z + j)).1 ∈ A := (φ _).2
        change (if hx : (φ (z + j)).1 ∈ A then (φ (φ.symm ⟨(φ (z + j)).1, hx⟩ + 1)).1 else _) = _
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        congr 2
        omega
    let h_aut := permToPowNatModFinAut e
    let h : SωStar := ⟨h_aut, mem_SωStar_iff.mpr ⟨e, rfl⟩⟩
    have hEp : { m ∈ e.toPartialEquiv.source | e.toPartialEquiv m ≠ m } = A := by
      ext m
      simp only [Equiv.toPartialEquiv_source, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        Equiv.toPartialEquiv_apply]
      by_cases hm : m ∈ A
      · simp only [hm, iff_true]
        change (if hx : m ∈ A then (φ (φ.symm ⟨m, hx⟩ + 1)).1 else m) ≠ m
        simp only [hm, ↓reduceDIte]
        intro heq
        have hsub : φ (φ.symm ⟨m, hm⟩ + 1) = ⟨m, hm⟩ := Subtype.ext heq
        nth_rw 2 [← φ.apply_symm_apply ⟨m, hm⟩] at hsub
        have hz := φ.injective hsub
        omega
      · simp only [hm, iff_false, not_not]
        change (if hx : m ∈ A then (φ (φ.symm ⟨m, hx⟩ + 1)).1 else m) = m
        simp [hm]
    have hvar_h : var h.1 (exists_isVar_SωStar h) =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A := by
      have hsup := (near_permutation_support (Set.isAlmostPermutation_toPartialEquiv e)).1
      rw [hEp, ← permToPowNatModFinAut_def] at hsup
      exact (isVar_var h.1 (exists_isVar_SωStar h)).unique hsup
    let C : Set ℕ := Set.range (fun k : ℤ => (φ ((n + 1 : ℤ) * k)).1)
    have hCA : C ⊆ A := by
      rintro _ ⟨k, rfl⟩
      exact (φ _).2
    have hCinf : C.Infinite := by
      apply Set.infinite_range_of_injective
      intro k₁ k₂ heq
      have hz := φ.injective (Subtype.ext heq)
      have hn0 : (n + 1 : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hn0 hz
    let c : PowNatModFin := (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient C
    have hc0 : c ≠ ⊥ := by
      intro hbot
      change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient C =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅ at hbot
      rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
        ← Set.bot_eq_empty, symmDiff_bot] at hbot
      exact hCinf hbot
    have hca : c ≤ (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A := by
      change (C \ A).Finite
      rw [Set.sdiff_eq_empty.mpr hCA]
      exact Set.finite_empty
    have hpow_apply : ∀ j : ℕ, (h.1 ^ j) c =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ((e ^ j) '' C) := by
      intro j
      induction j with
      | zero => simp [c]
      | succ j ih =>
        rw [pow_succ', RelIso.mul_apply, ih]
        change permToPowNatModFinAut e
          ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ((e ^ j) '' C)) = _
        rw [permToPowNatModFinAut_apply, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← pow_succ']
    have hdisj : Pairwise (fun i j : Fin (n + 1) =>
        (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) := by
      intro i j hij
      rw [hpow_apply i.1, hpow_apply j.1]
      change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (((e ^ i.1) '' C) ∩ ((e ^ j.1) '' C)) =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅
      have hempty : ((e ^ i.1) '' C) ∩ ((e ^ j.1) '' C) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨y₁, ⟨k₁, rfl⟩, rfl⟩, ⟨y₂, ⟨k₂, rfl⟩, heqy⟩⟩
        rw [he_pow i.1, he_pow j.1] at heqy
        have hz := φ.injective (Subtype.ext heqy)
        have hij' : (i.1 : ℤ) ≠ (j.1 : ℤ) := by
          intro hval
          apply hij
          exact Fin.ext (by omega)
        have hlt_i : (i.1 : ℤ) < n + 1 := by omega
        have hlt_j : (j.1 : ℤ) < n + 1 := by omega
        have hi0 : 0 ≤ (i.1 : ℤ) := by omega
        have hj0 : 0 ≤ (j.1 : ℤ) := by omega
        have hmod := congrArg (· % (n + 1 : ℤ)) hz.symm
        rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt hj0 hlt_j, Int.emod_eq_of_lt hi0 hlt_i] at hmod
        exact hij' hmod
      rw [hempty]
    have hpow_ne : h ^ n ≠ 1 := by
      intro heq
      have h1 : (h.1 ^ 0) c ⊓ (h.1 ^ n) c = ⊥ :=
        hdisj (show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ by
          intro hfin
          have hval := congrArg Fin.val hfin
          dsimp at hval
          omega)
      have h2 : h.1 ^ n = 1 := by rw [← Subgroup.coe_pow, heq, Subgroup.coe_one]
      rw [pow_zero, h2, RelIso.one_apply, inf_idem] at h1
      exact hc0 h1
    exact ⟨h, c, hc0, hca, hvar_h, hdisj, hpow_ne⟩

/-- **Proposition 2.3(b)** for `T_ω^*`. -/
theorem prop23b_TωStar {a : PowNatModFin} (ha0 : a ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) :
    ∃ h : TωStar, ∃ c : PowNatModFin, c ≠ ⊥ ∧ c ≤ a ∧
      var h.1 (exists_isVar_TωStar h) = a ∧
      Pairwise (fun i j : Fin (n + 1) => (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) ∧
      h ^ n ≠ 1 := by
  obtain ⟨h, c, hc0, hca, hvar, hdisj, hne⟩ := prop23b_SωStar ha0 n hn
  let hT : TωStar := ⟨h.1, SωStar_le_TωStar h.2⟩
  have hneT : hT ^ n ≠ 1 := fun heq => hne (Subtype.ext (by
    have h1 : h.1 ^ n = (1 : TωStar).1 := by
      simpa [hT] using congrArg Subtype.val heq
    simpa using h1))
  have hvarT : var hT.1 (exists_isVar_TωStar hT) = a := by rw [← hvar]
  exact ⟨hT, c, hc0, hca, hvarT, hdisj, hneT⟩

theorem isLocallyMoving_SωStar : IsLocallyMoving SωStar exists_isVar_SωStar := by
  intro a ha0
  obtain ⟨h, _, _, _, hvar, _, hne⟩ := prop23b_SωStar ha0 1 le_rfl
  refine ⟨h, by simpa using hne, hvar.le⟩

theorem isLocallyMoving_TωStar : IsLocallyMoving TωStar exists_isVar_TωStar := by
  intro a ha0
  obtain ⟨h, _, _, _, hvar, _, hne⟩ := prop23b_SωStar ha0 1 le_rfl
  let hT : TωStar := ⟨h.1, SωStar_le_TωStar h.2⟩
  have hhT : hT ≠ 1 := fun heq => hne (by
    have h1 : h.1 = 1 := congrArg Subtype.val heq
    simpa [pow_one] using Subtype.ext h1)
  have hvarT : var hT.1 (exists_isVar_TωStar hT) = a := by rw [← hvar]
  exact ⟨hT, hhT, hvarT.le⟩

/-- **Theorem 3.3** (`thm:support-order`) for `T_ω^*`. -/
theorem phiLe_iff_var_le_TωStar (f g : TωStar) :
    phiLe f g ↔ var f.1 (exists_isVar_TωStar f) ≤ var g.1 (exists_isVar_TωStar g) :=
  phiLe_iff_var_le isLocallyMoving_TωStar f g

/-- **Theorem 3.3** (`thm:support-order`) for `S_ω^*`. -/
theorem phiLe_iff_var_le_SωStar (f g : SωStar) :
    phiLe f g ↔ var f.1 (exists_isVar_SωStar f) ≤ var g.1 (exists_isVar_SωStar g) :=
  phiLe_iff_var_le isLocallyMoving_SωStar f g

/-- **Corollary 3.4** (`cor:support-equality`) for `T_ω^*`. -/
theorem phiEq_iff_var_eq_TωStar (f g : TωStar) :
    phiEq f g ↔ var f.1 (exists_isVar_TωStar f) = var g.1 (exists_isVar_TωStar g) :=
  phiEq_iff_var_eq isLocallyMoving_TωStar f g

/-- **Corollary 3.4** (`cor:support-equality`) for `S_ω^*`. -/
theorem phiEq_iff_var_eq_SωStar (f g : SωStar) :
    phiEq f g ↔ var f.1 (exists_isVar_SωStar f) = var g.1 (exists_isVar_SωStar g) :=
  phiEq_iff_var_eq isLocallyMoving_SωStar f g

end Lemma22

/-! ### 4. Boolean Completion of `𝒫(ℕ)/fin` and Extensions `T̂_ω^*`, `Ŝ_ω^*` -/

section BooleanCompletion

/-- The Dedekind–MacNeille Boolean completion `ℬ̂₀` of `ℬ₀ = 𝒫(ℕ)/fin`. -/
@[nolint defsWithUnderscore]
abbrev PowNatModFinCompletion : Type :=
  BooleanAlgebra.NormalIdeal PowNatModFin

theorem isAtomless_powNatModFin : BooleanAlgebra.IsAtomless PowNatModFin := by
  rw [BooleanAlgebra.isAtomless_iff]
  intro q hq
  induction q using Order.Ideal.BooleanQuotient.ind with
  | _ A =>
    have hAinf : A.Infinite := by
      intro hfin
      apply hq.ne'
      change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅
      rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
        ← Set.bot_eq_empty, symmDiff_bot]
      exact hfin
    let B : Set ℕ := Set.range (fun k : ℕ => Nat.nth (· ∈ A) (2 * k))
    have hBA : B ⊆ A := by
      rintro _ ⟨k, rfl⟩
      exact Nat.nth_mem_of_infinite hAinf _
    have hBinf : B.Infinite := by
      apply Set.infinite_range_of_injective
      intro k₁ k₂ heq
      have := Nat.nth_injective hAinf heq
      omega
    have hABinf : (A \ B).Infinite := by
      have hsub : Set.range (fun k : ℕ => Nat.nth (· ∈ A) (2 * k + 1)) ⊆ A \ B := by
        rintro _ ⟨k, rfl⟩
        refine ⟨Nat.nth_mem_of_infinite hAinf _, ?_⟩
        rintro ⟨k', hk'⟩
        have := Nat.nth_injective hAinf hk'
        omega
      refine Set.Infinite.mono hsub ?_
      apply Set.infinite_range_of_injective
      intro k₁ k₂ heq
      have := Nat.nth_injective hAinf heq
      omega
    let b := (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B
    refine ⟨b, ?_, ?_⟩
    · rw [bot_lt_iff_ne_bot]
      intro hbot
      change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient ∅ at hbot
      rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
        ← Set.bot_eq_empty, symmDiff_bot] at hbot
      exact hBinf hbot
    · rw [lt_iff_le_and_ne]
      refine ⟨?_, ?_⟩
      · change (B \ A).Finite
        rw [Set.sdiff_eq_empty.mpr hBA]
        exact Set.finite_empty
      · intro heq
        change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient B =
          (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A at heq
        rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff,
          Set.symmDiff_def, Set.finite_union] at heq
        exact hABinf heq.2

theorem isAtomless_powNatModFinCompletion :
    BooleanAlgebra.IsAtomless PowNatModFinCompletion := by
  rw [BooleanAlgebra.isAtomless_iff]
  intro I hI
  have hIne : I ≠ ⊥ := hI.ne'
  obtain ⟨a, ha0, haI⟩ := (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem
    (B := PowNatModFin)).2 I hIne
  obtain ⟨b, hb0, hba⟩ := isAtomless_powNatModFin.exists_lt_lt a (bot_lt_iff_ne_bot.mpr ha0)
  have hof : StrictMono (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin) :=
    (OrderHomClass.monotone
      (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin)).strictMono_of_injective
      (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem (B := PowNatModFin)).1
  refine ⟨BooleanAlgebra.NormalIdeal.ofElem PowNatModFin b, ?_, ?_⟩
  · rw [← map_bot (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin)]
    exact hof hb0
  · exact (hof hba).trans_le haI

private lemma disjointPolar_image_orderIso {B : Type*} [BooleanAlgebra B] (e : B ≃o B)
    (S : Set B) :
    BooleanAlgebra.disjointPolar (e '' S) = e '' BooleanAlgebra.disjointPolar S := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, fun x hx => ?_, e.apply_symm_apply y⟩
    rw [disjoint_iff, ← e.symm_apply_apply x, ← map_inf]
    have hdisj : Disjoint (e x) y := hy (e x) ⟨x, hx, rfl⟩
    rw [disjoint_iff] at hdisj
    have he := congrArg e.symm hdisj
    simpa using he
  · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
    rw [disjoint_iff, ← map_inf, (disjoint_iff.mp (hz x hx)), e.map_bot]

/-- Canonical extension of an automorphism of `𝒫(ℕ)/fin` to its Boolean completion
`PowNatModFinCompletion`. -/
@[nolint defsWithUnderscore]
def extendToCompletionHom :
    (PowNatModFin ≃o PowNatModFin) →* (PowNatModFinCompletion ≃o PowNatModFinCompletion) where
  toFun e :=
    { toFun := fun I => ⟨e '' (I : Set PowNatModFin), by
        rw [disjointPolar_image_orderIso, disjointPolar_image_orderIso,
          I.disjointPolar_disjointPolar_coe]⟩
      invFun := fun I => ⟨e.symm '' (I : Set PowNatModFin), by
        rw [disjointPolar_image_orderIso, disjointPolar_image_orderIso,
          I.disjointPolar_disjointPolar_coe]⟩
      left_inv := fun I => SetLike.coe_injective (by
        change e.symm '' (e '' (I : Set PowNatModFin)) = (I : Set PowNatModFin)
        ext x
        simp)
      right_inv := fun I => SetLike.coe_injective (by
        change e '' (e.symm '' (I : Set PowNatModFin)) = (I : Set PowNatModFin)
        ext x
        simp)
      map_rel_iff' := fun {I J} => by
        change (e '' (I : Set PowNatModFin) ⊆ e '' (J : Set PowNatModFin)) ↔
          ((I : Set PowNatModFin) ⊆ (J : Set PowNatModFin))
        exact Set.image_subset_image_iff e.injective }
  map_one' := by
    ext I x
    simp
    rfl
  map_mul' e₁ e₂ := by
    ext I x
    simp [Set.image_image]

theorem extendToCompletionHom_apply_ofElem (e : PowNatModFin ≃o PowNatModFin) (a : PowNatModFin) :
    extendToCompletionHom e (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a) =
      BooleanAlgebra.NormalIdeal.ofElem PowNatModFin (e a) := by
  ext x
  change x ∈ e '' (Set.Iic a) ↔ x ≤ e a
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact e.monotone hy
  · intro hle
    exact ⟨e.symm x, Set.mem_Iic.mpr (by simpa using e.symm.monotone hle),
      e.apply_symm_apply x⟩

theorem extendToCompletionHom_injective : Function.Injective extendToCompletionHom := by
  intro e₁ e₂ heq
  ext a
  apply (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem (B := PowNatModFin)).1
  rw [← extendToCompletionHom_apply_ofElem e₁ a, ← extendToCompletionHom_apply_ofElem e₂ a, heq]

/-- The extended group `T̂_ω^* ≤ Aut(ℬ̂₀)`. -/
@[nolint defsWithUnderscore]
def TωStarHat : Subgroup (PowNatModFinCompletion ≃o PowNatModFinCompletion) :=
  TωStar.map extendToCompletionHom

/-- The extended group `Ŝ_ω^* ≤ Aut(ℬ̂₀)`. -/
@[nolint defsWithUnderscore]
def SωStarHat : Subgroup (PowNatModFinCompletion ≃o PowNatModFinCompletion) :=
  SωStar.map extendToCompletionHom

/-- Group isomorphism `T_ω^* ≃* T̂_ω^*`. -/
@[nolint defsWithUnderscore]
noncomputable def TωStarMulEquivHat : TωStar ≃* TωStarHat :=
  Subgroup.equivMapOfInjective TωStar extendToCompletionHom extendToCompletionHom_injective

/-- Group isomorphism `S_ω^* ≃* Ŝ_ω^*`. -/
@[nolint defsWithUnderscore]
noncomputable def SωStarMulEquivHat : SωStar ≃* SωStarHat :=
  Subgroup.equivMapOfInjective SωStar extendToCompletionHom extendToCompletionHom_injective

private lemma isVar_extendToCompletion {e : PowNatModFin ≃o PowNatModFin} {v : PowNatModFin}
    (hv : IsVar e v) :
    IsVar (extendToCompletionHom e) (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v) := by
  refine ⟨fun I hI => ?_, fun U hU => ?_⟩
  · by_contra hnot
    let J := I ⊓ (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v)ᶜ
    have hJ0 : J ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
    obtain ⟨a, ha0, haJ⟩ := (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem
      (B := PowNatModFin)).2 J hJ0
    have haI : BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a ≤ I := haJ.trans inf_le_left
    have hav : BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a ≤
        (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v)ᶜ := haJ.trans inf_le_right
    have hadisj : a ⊓ v = ⊥ := by
      apply (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem (B := PowNatModFin)).1
      rw [map_inf, map_bot]
      rw [← le_bot_iff]
      calc
        BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a ⊓
            BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v ≤
            (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v)ᶜ ⊓
            BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v := inf_le_inf_right _ hav
        _ = ⊥ := compl_inf_eq_bot
    have hea : e a = a := hv.fixes_of_disjoint hadisj
    have hbot : BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a = ⊥ := by
      rw [← le_bot_iff, ← hI]
      refine le_inf ?_ haI
      rw [← hea, ← extendToCompletionHom_apply_ofElem e a]
      exact (extendToCompletionHom e).monotone haI
    exact ha0 ((BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem
      (B := PowNatModFin)).1 (by simpa using hbot))
  · have hsub : BooleanAlgebra.NormalIdeal.ofElem PowNatModFin v ≤ U := by
      apply (BooleanAlgebra.NormalIdeal.isLUB_image_ofElem hv).2
      rintro x ⟨a, ha, rfl⟩
      apply hU
      change extendToCompletionHom e (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a) ⊓
        BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a = ⊥
      rw [extendToCompletionHom_apply_ofElem, ← map_inf, ha, map_bot]
    exact hsub

/-- `Ŝ_ω^*` is locally moving on `PowNatModFinCompletion`. -/
theorem isLocallyMovingComplete_SωStarHat : IsLocallyMovingComplete SωStarHat := by
  intro I hI0
  obtain ⟨a, ha0, haI⟩ := (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem
    (B := PowNatModFin)).2 I hI0
  obtain ⟨h, _, _, _, hvar, _, hne⟩ := prop23b_SωStar ha0 1 le_rfl
  let hhat : SωStarHat := ⟨extendToCompletionHom h.1, ⟨h.1, h.2, rfl⟩⟩
  refine ⟨hhat, ?_, ?_⟩
  · intro heq
    apply hne
    have h1 : extendToCompletionHom h.1 = 1 := congrArg Subtype.val heq
    have h2 : h.1 = 1 := extendToCompletionHom_injective (by simpa using h1)
    simpa using Subtype.ext h2
  · have hvar_hat : IsVar hhat.1 (BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a) := by
      rw [← hvar]
      exact isVar_extendToCompletion (isVar_var h.1 (exists_isVar_SωStar h))
    have heq : var hhat.1 (exists_isVar_of_complete hhat.1) =
        BooleanAlgebra.NormalIdeal.ofElem PowNatModFin a :=
      (isVar_var hhat.1 (exists_isVar_of_complete hhat.1)).unique hvar_hat
    rw [heq]
    exact haI

/-- `T̂_ω^*` is locally moving on `PowNatModFinCompletion`. -/
theorem isLocallyMovingComplete_TωStarHat : IsLocallyMovingComplete TωStarHat := by
  intro I hI0
  obtain ⟨hhat, hh1, hhI⟩ := isLocallyMovingComplete_SωStarHat I hI0
  have hmem : hhat.1 ∈ TωStarHat := by
    rcases hhat.2 with ⟨x, hx, hx_eq⟩
    rw [← hx_eq]
    exact ⟨x, SωStar_le_TωStar hx, rfl⟩
  let hT : TωStarHat := ⟨hhat.1, hmem⟩
  refine ⟨hT, fun heq => ?_, hhI⟩
  have h1 : hhat.1 = 1 := congrArg Subtype.val heq
  exact hh1 (Subtype.ext h1)

end BooleanCompletion

end Papers.arxiv_math_0312472
