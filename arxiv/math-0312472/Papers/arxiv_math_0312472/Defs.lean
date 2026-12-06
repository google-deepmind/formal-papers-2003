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

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.BooleanMetric
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.Automorphism
public import PaperLib.MeasureTheory.Measure.AtomlessBorelIsomorphism
public import PaperLib.Order.BooleanAlgebra.AlmostPermutation
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Definitions, Group Carriers, Support Calculus, and Centralizer-Cover Lemma

This module introduces the four automorphism groups studied in `arXiv:math/0312472v2`
(`Aut(M)`, `MPAut(M)`, `T_ω^*`, `S_ω^*`), the support predicates `var` and `fix`
(Definition 2.1), the pure group-theoretic formulas `φ₁`, `D₁`, `V`, `φ_≤`, `φ_=` (Definition 3.1),
standard support identities (Equations (1)–(3)), and Lemma A.1 (`centralizer_cover`).
-/

public section

namespace Papers.arxiv_math_0312472

open scoped unitInterval

/-! ### 1. The Four Automorphism Groups -/

/-- The standard Lebesgue measure algebra `M` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
abbrev LebesgueMeasureAlgebra : Type :=
  MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)

/-- The full Boolean-algebra automorphism group `Aut(M)`. -/
@[nolint defsWithUnderscore]
abbrev AutMeasureAlgebra : Type :=
  LebesgueMeasureAlgebra ≃o LebesgueMeasureAlgebra

/-- The subgroup `MPAut(M) ≤ Aut(M)` of measure-preserving automorphisms. -/
@[nolint defsWithUnderscore]
def MPAutMeasureAlgebra : Subgroup AutMeasureAlgebra where
  carrier := { f : AutMeasureAlgebra | ∀ a : LebesgueMeasureAlgebra, (f a).measure = a.measure }
  mul_mem' {f g} hf hg a := by
    change (f (g a)).measure = a.measure
    rw [hf, hg]
  one_mem' _ := rfl
  inv_mem' {f} hf a := by
    have h := hf (f⁻¹ a)
    simp only [RelIso.apply_inv_self] at h
    exact h.symm

@[simp]
theorem mem_MPAutMeasureAlgebra_iff {f : AutMeasureAlgebra} :
    f ∈ MPAutMeasureAlgebra ↔ ∀ a : LebesgueMeasureAlgebra, (f a).measure = a.measure :=
  Iff.rfl

/-- `MPAutMeasureAlgebra` is canonically isomorphic to `(MeasureTheory.MeasureAlgebraAut volume)ᵐᵒᵖ`
(opposite due to composition vs. pullback multiplication order). -/
@[nolint defsWithUnderscore]
def mpAutMulEquiv :
    MPAutMeasureAlgebra ≃*
      (MeasureTheory.MeasureAlgebraAut
        (MeasureTheory.volume : MeasureTheory.Measure unitInterval))ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨f.1, f.2⟩
  invFun f := ⟨f.unop.toOrderIso, f.unop.measure_map⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := MulOpposite.unop_injective (MeasureTheory.MeasureAlgebraAut.ext fun _ => rfl)
  map_mul' _ _ := MulOpposite.unop_injective (MeasureTheory.MeasureAlgebraAut.ext fun _ => rfl)

/-- The quotient Boolean algebra `𝒫(ℕ)/fin`. -/
@[nolint defsWithUnderscore]
abbrev PowNatModFin : Type :=
  (Order.Ideal.finiteIdeal ℕ).BooleanQuotient

/-- The group `T_ω^*` of trivial automorphisms of `𝒫(ℕ)/fin` induced by near permutations. -/
@[nolint defsWithUnderscore]
def TωStar : Subgroup (PowNatModFin ≃o PowNatModFin) where
  carrier := { f : PowNatModFin ≃o PowNatModFin | Order.Ideal.IsTrivialBooleanQuotientAut f }
  mul_mem' {_ _} hf hg := Order.Ideal.IsTrivialBooleanQuotientAut.trans hg hf
  one_mem' := Order.Ideal.isTrivialBooleanQuotientAut_refl ℕ
  inv_mem' hf := hf.symm

@[simp]
theorem mem_TωStar_iff {f : PowNatModFin ≃o PowNatModFin} :
    f ∈ TωStar ↔ Order.Ideal.IsTrivialBooleanQuotientAut f :=
  Iff.rfl

/-- Group homomorphism sending a total permutation `e : Equiv.Perm ℕ` to the induced
automorphism of `𝒫(ℕ)/fin`. -/
@[nolint defsWithUnderscore]
def permToPowNatModFinAut : Equiv.Perm ℕ →* (PowNatModFin ≃o PowNatModFin) where
  toFun e := Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv e)
  map_one' := by
    ext q
    induction q using Order.Ideal.BooleanQuotient.ind with
    | _ A =>
      change Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv (1 : Equiv.Perm ℕ))
        ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A) =
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A
      rw [Order.Ideal.almostPermAut_mk]
      simp
  map_mul' e₁ e₂ := by
    ext q
    induction q using Order.Ideal.BooleanQuotient.ind with
    | _ A =>
      change Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv (e₁ * e₂))
        ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A) =
        (Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv e₁))
          (Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv e₂)
            ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A))
      rw [Order.Ideal.almostPermAut_mk, Order.Ideal.almostPermAut_mk,
        Order.Ideal.almostPermAut_mk]
      simp [Set.image_comp]

@[simp]
theorem permToPowNatModFinAut_apply (e : Equiv.Perm ℕ) (A : Set ℕ) :
    permToPowNatModFinAut e ((Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient A) =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (e '' A) :=
  Order.Ideal.almostPermAut_mk (Set.isAlmostPermutation_toPartialEquiv e) A

theorem permToPowNatModFinAut_def (e : Equiv.Perm ℕ) :
    permToPowNatModFinAut e =
      Order.Ideal.almostPermAut (Set.isAlmostPermutation_toPartialEquiv e) := by rfl

/-- Two permutations of `ℕ` that differ on a finite set induce the same automorphism of
`𝒫(ℕ)/fin`. -/
theorem permToPowNatModFinAut_eq_of_finite_diff {e₁ e₂ : Equiv.Perm ℕ}
    (hfin : { n : ℕ | e₁ n ≠ e₂ n }.Finite) :
    permToPowNatModFinAut e₁ = permToPowNatModFinAut e₂ := by
  ext q
  induction q using Quotient.ind with
  | _ A =>
    change (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (e₁ '' A) =
      (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient (e₂ '' A)
    rw [Order.Ideal.mkBooleanQuotient_eq_iff, Order.Ideal.mem_finiteIdeal_iff, Set.symmDiff_def,
      Set.finite_union]
    refine ⟨(hfin.image e₁).subset ?_, (hfin.image e₂).subset ?_⟩
    · rintro y ⟨⟨x, hxA, rfl⟩, hy⟩
      refine ⟨x, ?_, rfl⟩
      intro heq
      exact hy ⟨x, hxA, heq.symm⟩
    · rintro y ⟨⟨x, hxA, rfl⟩, hy⟩
      refine ⟨x, ?_, rfl⟩
      intro heq
      exact hy ⟨x, hxA, heq⟩

/-- The subgroup `S_ω^* ≤ T_ω^*` of automorphisms of `𝒫(ℕ)/fin` induced by permutations of `ℕ`. -/
@[nolint defsWithUnderscore]
def SωStar : Subgroup (PowNatModFin ≃o PowNatModFin) :=
  permToPowNatModFinAut.range

@[simp]
theorem mem_SωStar_iff {f : PowNatModFin ≃o PowNatModFin} :
    f ∈ SωStar ↔ ∃ e : Equiv.Perm ℕ, permToPowNatModFinAut e = f :=
  Iff.rfl

theorem SωStar_le_TωStar : SωStar ≤ TωStar := by
  rintro f ⟨e, rfl⟩
  exact ⟨e.toPartialEquiv, Set.isAlmostPermutation_toPartialEquiv e, rfl⟩

/-! ### 2. Supports, Centralizers, and Commutators (Definition 2.1) -/

/-- `IsVar f v` means `v = ⋁ {a : B | f a ⊓ a = ⊥}` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def IsVar {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (v : B) : Prop :=
  IsLUB {a : B | f a ⊓ a = ⊥} v

/-- `IsFix f w` means `w = ⋁ {a : B | ∀ b ≤ a, f b = b}` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def IsFix {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (w : B) : Prop :=
  IsLUB {a : B | ∀ b ≤ a, f b = b} w

/-- Choice of `var(f)` when the supremum defining `IsVar f` exists. -/
@[nolint defsWithUnderscore]
noncomputable def var {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (hf : ∃ v, IsVar f v) : B :=
  Classical.choose hf

theorem isVar_var {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (hf : ∃ v, IsVar f v) :
    IsVar f (var f hf) :=
  Classical.choose_spec hf

/-- Choice of `fix(f)` when the supremum defining `IsFix f` exists. -/
@[nolint defsWithUnderscore]
noncomputable def fix {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (hf : ∃ w, IsFix f w) : B :=
  Classical.choose hf

theorem isFix_fix {B : Type*} [BooleanAlgebra B] (f : B ≃o B) (hf : ∃ w, IsFix f w) :
    IsFix f (fix f hf) :=
  Classical.choose_spec hf

/-- In a complete Boolean algebra, `IsVar f (sSup {a | f a ⊓ a = ⊥})` always holds. -/
theorem exists_isVar_of_complete {B : Type*} [CompleteBooleanAlgebra B] (f : B ≃o B) :
    ∃ v, IsVar f v :=
  ⟨sSup {a : B | f a ⊓ a = ⊥}, isLUB_sSup _⟩

/-- In `LebesgueMeasureAlgebra`, every automorphism has a variation supremum. -/
theorem exists_isVar_lebesgue (f : AutMeasureAlgebra) : ∃ v, IsVar f v := by
  let _ : CompleteBooleanAlgebra LebesgueMeasureAlgebra :=
    MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure
  exact exists_isVar_of_complete f

/-- `Sp_G(a) = {g ∈ G | var(g) ≤ a}` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def Sp {B : Type*} [BooleanAlgebra B] (G : Subgroup (B ≃o B))
    (hvar : ∀ g : G, ∃ v, IsVar g.1 v) (a : B) : Set G :=
  { g : G | var g.1 (hvar g) ≤ a }

/-- `Sp_G^*(a) = {g ∈ G | var(g) = a}` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def SpStar {B : Type*} [BooleanAlgebra B] (G : Subgroup (B ≃o B))
    (hvar : ∀ g : G, ∃ v, IsVar g.1 v) (a : B) : Set G :=
  { g : G | var g.1 (hvar g) = a }

/-- Centralizer `Z(X) = {g ∈ G | ∀ x ∈ X, g x = x g}` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def centralizerSet {G : Type*} [Group G] (X : Set G) : Set G :=
  { g : G | ∀ x ∈ X, g * x = x * g }

/-- Centralizer `Z(f) = Z({f})` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def centralizerElem {G : Type*} [Group G] (f : G) : Set G :=
  centralizerSet {f}

@[simp]
theorem mem_centralizerSet_iff {G : Type*} [Group G] {X : Set G} {g : G} :
    g ∈ centralizerSet X ↔ ∀ x ∈ X, g * x = x * g :=
  Iff.rfl

@[simp]
theorem mem_centralizerElem_iff {G : Type*} [Group G] {f g : G} :
    g ∈ centralizerElem f ↔ g * f = f * g := by
  simp [centralizerElem]

/-- Conjugation convention `f^h = h f h⁻¹` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def conj {G : Type*} [Group G] (f h : G) : G :=
  h * f * h⁻¹

theorem conj_def {G : Type*} [Group G] (f h : G) : conj f h = h * f * h⁻¹ := rfl

/-- Commutator convention `[f, g] = f g f⁻¹ g⁻¹` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def comm {G : Type*} [Group G] (f g : G) : G :=
  f * g * f⁻¹ * g⁻¹

theorem comm_def {G : Type*} [Group G] (f g : G) : comm f g = f * g * f⁻¹ * g⁻¹ := rfl

/-- Iterated commutator `[h, f, g] = [[h, f], g]` (Definition 2.1). -/
@[expose, nolint defsWithUnderscore]
def comm3 {G : Type*} [Group G] (h f g : G) : G :=
  comm (comm h f) g

theorem comm3_def {G : Type*} [Group G] (h f g : G) : comm3 h f g = comm (comm h f) g := rfl

theorem comm_eq_one_iff {G : Type*} [Group G] {f g : G} :
    comm f g = 1 ↔ f * g = g * f := by
  constructor
  · intro h
    have h' : f * g * f⁻¹ * g⁻¹ = 1 := h
    calc
      f * g = (f * g * f⁻¹ * g⁻¹) * g * f := by group
      _ = 1 * g * f := by rw [h']
      _ = g * f := by simp
  · intro h
    simp [comm, h, mul_assoc]

theorem comm_ne_one_iff {G : Type*} [Group G] {f g : G} :
    comm f g ≠ 1 ↔ f * g ≠ g * f :=
  not_congr comm_eq_one_iff

theorem conj_pow {G : Type*} [Group G] (f h : G) (n : ℕ) :
    (conj f h) ^ n = conj (f ^ n) h := by
  induction n with
  | zero => simp [conj]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    simp [conj, mul_assoc]

/-! ### 3. Group-Theoretic Support Order (Definition 3.1) -/

/-- `φ₁(f, f')` in the pure group language (Definition 3.1). -/
@[expose, nolint defsWithUnderscore]
def phi1 {G : Type*} [Group G] (f f' : G) : Prop :=
  ∀ g : G, comm g f ≠ 1 →
    ∃ f₁ ∈ centralizerElem f', ∃ f₂ ∈ centralizerElem f',
      comm3 g f₁ f₂ ≠ 1 ∧ comm (comm3 g f₁ f₂) f' = 1

/-- `D₁(f) = {f' ∈ G | φ₁(f, f')}` (Definition 3.1). -/
@[expose, nolint defsWithUnderscore]
def D1 {G : Type*} [Group G] (f : G) : Set G :=
  { f' : G | phi1 f f' }

/-- `V(f) = Z({(f')¹² : f' ∈ D₁(f)})` (Definition 3.1). -/
@[expose, nolint defsWithUnderscore]
def V {G : Type*} [Group G] (f : G) : Set G :=
  centralizerSet ((fun f' : G => f' ^ 12) '' D1 f)

/-- `φ_≤(f, g) ↔ V(f) ⊆ V(g)` (Definition 3.1). -/
@[expose, nolint defsWithUnderscore]
def phiLe {G : Type*} [Group G] (f g : G) : Prop :=
  V f ⊆ V g

theorem phiLe_iff {G : Type*} [Group G] (f g : G) : phiLe f g ↔ V f ⊆ V g := Iff.rfl

/-- `φ_=(f, g) ↔ φ_≤(f, g) ∧ φ_≤(g, f)` (Definition 3.1). -/
@[expose, nolint defsWithUnderscore]
def phiEq {G : Type*} [Group G] (f g : G) : Prop :=
  phiLe f g ∧ phiLe g f

theorem phiEq_iff {G : Type*} [Group G] (f g : G) : phiEq f g ↔ phiLe f g ∧ phiLe g f := Iff.rfl

section GroupIsoInvariance

variable {H G : Type*} [Group H] [Group G] (Φ : H ≃* G)

theorem map_comm (a b : H) : Φ (comm a b) = comm (Φ a) (Φ b) := by
  simp [comm]

theorem map_comm3 (a b c : H) : Φ (comm3 a b c) = comm3 (Φ a) (Φ b) (Φ c) := by
  simp [comm3, comm]

theorem phi1_map_iff (f f' : H) : phi1 (Φ f) (Φ f') ↔ phi1 f f' := by
  constructor
  · intro h g hg
    have hg' : comm (Φ g) (Φ f) ≠ 1 := by
      rw [← map_comm]; exact fun heq => hg (Φ.injective (by simpa using heq))
    obtain ⟨f₁', hf₁', f₂', hf₂', hne, hcomm⟩ := h (Φ g) hg'
    refine ⟨Φ.symm f₁', ?_, Φ.symm f₂', ?_, ?_, ?_⟩
    · rw [mem_centralizerElem_iff] at hf₁' ⊢
      apply Φ.injective
      simpa using hf₁'
    · rw [mem_centralizerElem_iff] at hf₂' ⊢
      apply Φ.injective
      simpa using hf₂'
    · intro heq
      apply hne
      have := congrArg Φ heq
      simpa [map_comm3] using this
    · apply Φ.injective
      simpa [map_comm, map_comm3] using hcomm
  · intro h g' hg'
    have hg : comm (Φ.symm g') f ≠ 1 := by
      intro heq
      apply hg'
      have := congrArg Φ heq
      simpa [map_comm] using this
    obtain ⟨f₁, hf₁, f₂, hf₂, hne, hcomm⟩ := h (Φ.symm g') hg
    refine ⟨Φ f₁, ?_, Φ f₂, ?_, ?_, ?_⟩
    · rw [mem_centralizerElem_iff] at hf₁ ⊢
      rw [← map_mul, ← map_mul, hf₁]
    · rw [mem_centralizerElem_iff] at hf₂ ⊢
      rw [← map_mul, ← map_mul, hf₂]
    · intro heq
      apply hne
      apply Φ.injective
      simpa [map_comm3] using heq
    · have := congrArg Φ hcomm
      simpa [map_comm, map_comm3] using this

theorem mem_V_map_iff (f u : H) : Φ u ∈ V (Φ f) ↔ u ∈ V f := by
  simp only [V, mem_centralizerSet_iff, Set.mem_image, D1, Set.mem_ofPred_eq,
    forall_exists_index, and_imp]
  constructor
  · rintro h _ x hx rfl
    apply Φ.injective
    rw [map_mul, map_mul, map_pow]
    exact h (Φ x ^ 12) (Φ x) ((phi1_map_iff Φ f x).mpr hx) rfl
  · rintro h _ x' hx' rfl
    rw [← Φ.apply_symm_apply x', ← map_pow, ← map_mul, ← map_mul]
    congr 1
    have hx'' : phi1 f (Φ.symm x') := (phi1_map_iff Φ f (Φ.symm x')).mp (by simpa using hx')
    simpa [map_pow] using h ((Φ.symm x') ^ 12) (Φ.symm x') hx'' rfl

theorem phiLe_map_iff (f g : H) : phiLe (Φ f) (Φ g) ↔ phiLe f g := by
  simp only [phiLe, Set.subset_def]
  constructor
  · intro h u hu
    rw [← mem_V_map_iff Φ]
    exact h (Φ u) ((mem_V_map_iff Φ f u).mpr hu)
  · intro h u' hu'
    rw [← Φ.apply_symm_apply u', mem_V_map_iff] at hu' ⊢
    exact h (Φ.symm u') hu'

theorem phiEq_map_iff (f g : H) : phiEq (Φ f) (Φ g) ↔ phiEq f g :=
  and_congr (phiLe_map_iff Φ f g) (phiLe_map_iff Φ g f)

end GroupIsoInvariance

/-! ### 4. Support Identities and Elementary Properties -/

section SupportCalculus

variable {B : Type*} [BooleanAlgebra B]

theorem IsVar.unique {f : B ≃o B} {v₁ v₂ : B} (h₁ : IsVar f v₁) (h₂ : IsVar f v₂) :
    v₁ = v₂ :=
  IsLUB.unique h₁ h₂

theorem IsVar.le_var {f : B ≃o B} {v a : B} (hv : IsVar f v) (ha : f a ⊓ a = ⊥) :
    a ≤ v :=
  hv.1 ha

theorem IsVar.var_le {f : B ≃o B} {v u : B} (hv : IsVar f v)
    (hu : ∀ a : B, f a ⊓ a = ⊥ → a ≤ u) : v ≤ u :=
  hv.2 hu

theorem IsVar.exists_disjoint_of_le {f : B ≃o B} {v d : B} (hv : IsVar f v)
    (hd0 : d ≠ ⊥) (hdv : d ≤ v) : ∃ b : B, b ≠ ⊥ ∧ b ≤ d ∧ b ⊓ f b = ⊥ := by
  by_contra hnone
  push Not at hnone
  have hle : v ≤ dᶜ := hv.var_le fun a ha => by
    have hda : d ⊓ a = ⊥ := by
      by_contra hne
      have ha' : f (d ⊓ a) ⊓ (d ⊓ a) = ⊥ := by
        have hmono : f (d ⊓ a) ≤ f a := f.monotone inf_le_right
        rw [← le_bot_iff] at ha ⊢
        calc
          f (d ⊓ a) ⊓ (d ⊓ a) ≤ f a ⊓ a := inf_le_inf hmono inf_le_right
          _ ≤ ⊥ := ha
      have hdisj := hnone (d ⊓ a) hne inf_le_left
      rw [inf_comm] at hdisj
      exact hdisj ha'
    exact (disjoint_iff.mpr hda).symm.le_compl_right
  have hbot : d = ⊥ := by
    rw [← le_bot_iff]
    calc
      d ≤ d ⊓ v := le_inf le_rfl hdv
      _ ≤ d ⊓ dᶜ := inf_le_inf_left d hle
      _ = ⊥ := inf_compl_eq_bot
  exact hd0 hbot

theorem IsVar.fixes_of_disjoint {f : B ≃o B} {v b : B} (hv : IsVar f v)
    (hb : b ⊓ v = ⊥) : f b = b := by
  have hle1 : b ≤ f b := by
    by_contra hnot
    have hne : b \ f b ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
    have hw : f (b \ f b) ⊓ (b \ f b) = ⊥ := by
      have h1 : f (b \ f b) ≤ f b := f.monotone sdiff_le
      rw [← le_bot_iff]
      calc
        f (b \ f b) ⊓ (b \ f b) ≤ f b ⊓ (b \ f b) := inf_le_inf_right _ h1
        _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_right
    have hle_v : b \ f b ≤ v := hv.le_var hw
    have hbot : b \ f b = ⊥ := by
      rw [← le_bot_iff]
      calc
        b \ f b ≤ b ⊓ v := le_inf sdiff_le hle_v
        _ = ⊥ := hb
    exact hne hbot
  have hle2 : f b ≤ b := by
    by_contra hnot
    have hne : f b \ b ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
    let w := f⁻¹ (f b \ b)
    have hw_ne : w ≠ ⊥ := fun h => hne (by
      have := congrArg f h
      simpa [w] using this)
    have hw_le : w ≤ b := by
      have : f w ≤ f b := by simp [w, sdiff_le]
      exact (f.map_rel_iff).mp this
    have hw_disj : f w ⊓ w = ⊥ := by
      have h1 : f w = f b \ b := by simp [w]
      rw [h1, ← le_bot_iff]
      calc
        (f b \ b) ⊓ w ≤ (f b \ b) ⊓ b := inf_le_inf_left _ hw_le
        _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left
    have hw_le_v : w ≤ v := hv.le_var hw_disj
    have hbot : w = ⊥ := by
      rw [← le_bot_iff]
      calc
        w ≤ b ⊓ v := le_inf hw_le hw_le_v
        _ = ⊥ := hb
    exact hw_ne hbot
  exact le_antisymm hle2 hle1

theorem IsVar.fixes_of_le_compl {f : B ≃o B} {v b : B} (hv : IsVar f v)
    (hb : b ≤ vᶜ) : f b = b :=
  hv.fixes_of_disjoint (le_bot_iff.mp (calc
    b ⊓ v ≤ vᶜ ⊓ v := inf_le_inf_right v hb
    _ = ⊥ := compl_inf_eq_bot))

theorem IsVar.eq_one_of_var_eq_bot {f : B ≃o B} (hv : IsVar f ⊥) : f = 1 := by
  ext b
  exact hv.fixes_of_disjoint (inf_bot_eq b)

theorem IsVar.var_eq_bot_of_eq_one {f : B ≃o B} (hf : f = 1) : IsVar f ⊥ := by
  subst hf
  refine ⟨fun a ha => by simpa using ha, fun u _ => bot_le⟩

theorem IsVar.eq_one_iff {f : B ≃o B} {v : B} (hv : IsVar f v) : f = 1 ↔ v = ⊥ :=
  ⟨fun h => IsLUB.unique hv (IsVar.var_eq_bot_of_eq_one h),
    fun h => IsVar.eq_one_of_var_eq_bot (h ▸ hv)⟩

theorem IsVar.ne_one_iff {f : B ≃o B} {v : B} (hv : IsVar f v) : f ≠ 1 ↔ v ≠ ⊥ :=
  not_congr hv.eq_one_iff

theorem IsVar.map_inv_disjoint {f : B ≃o B} {a : B} (ha : f a ⊓ a = ⊥) :
    f⁻¹ a ⊓ a = ⊥ := by
  apply f.injective
  rw [map_inf, f.map_bot, RelIso.apply_inv_self, inf_comm]
  exact ha

theorem IsVar.inv {f : B ≃o B} {v : B} (hv : IsVar f v) : IsVar f⁻¹ v := by
  refine ⟨fun a ha => hv.le_var ?_, fun u hu => hv.var_le fun a ha => hu ?_⟩
  · apply f⁻¹.injective
    rw [map_inf, f⁻¹.map_bot, RelIso.inv_apply_self, inf_comm]
    exact ha
  · exact IsVar.map_inv_disjoint ha

/-- Equation (1): `var(u^h) = h(var(u))`. -/
theorem IsVar.conj {u h : B ≃o B} {v : B} (hu : IsVar u v) :
    IsVar (Papers.arxiv_math_0312472.conj u h) (h v) := by
  refine ⟨fun a ha => ?_, fun w hw => ?_⟩
  · rw [← h.apply_inv_self a]
    apply h.monotone
    apply hu.le_var
    apply h.injective
    rw [map_inf, h.map_bot, RelIso.apply_inv_self]
    exact ha
  · rw [← h.apply_inv_self w]
    apply h.monotone
    apply hu.var_le
    intro a ha
    rw [← h.le_iff_le, RelIso.apply_inv_self]
    apply hw
    change Papers.arxiv_math_0312472.conj u h (h a) ⊓ h a = ⊥
    have hact : Papers.arxiv_math_0312472.conj u h (h a) = h (u a) := by
      simp [Papers.arxiv_math_0312472.conj, RelIso.mul_apply]
    rw [hact, ← map_inf, ha, h.map_bot]

theorem IsVar.apply_var {f : B ≃o B} {v : B} (hv : IsVar f v) : f v = v := by
  have h1 : f * f * f⁻¹ = f := by simp
  have hv1 : IsVar (Papers.arxiv_math_0312472.conj f f) (f v) := hv.conj
  change IsVar (f * f * f⁻¹) (f v) at hv1
  rw [h1] at hv1
  exact hv1.unique hv

theorem IsVar.apply_eq_self_of_le {f : B ≃o B} {v a : B} (hv : IsVar f v) (hva : v ≤ a) :
    f a = a := by
  have hca : aᶜ ⊓ v = ⊥ := by
    rw [← le_bot_iff]
    calc
      aᶜ ⊓ v ≤ aᶜ ⊓ a := inf_le_inf_left aᶜ hva
      _ = ⊥ := compl_inf_eq_bot
  have hfix : f aᶜ = aᶜ := hv.fixes_of_disjoint hca
  rw [map_compl] at hfix
  exact compl_injective hfix

/-- Equation (2): `var(uv) ≤ var(u) ⊔ var(v)`. -/
theorem IsVar.mul_le {u v : B ≃o B} {vu vv w : B} (hu : IsVar u vu) (hv : IsVar v vv)
    (hw : IsVar (u * v) w) : w ≤ vu ⊔ vv := by
  apply hw.var_le
  intro a ha
  have hcompl : (a \ (vu ⊔ vv)) ⊓ (vu ⊔ vv) = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left
  have hdu : (a \ (vu ⊔ vv)) ⊓ vu = ⊥ :=
    le_bot_iff.mp (hcompl ▸ inf_le_inf_left _ le_sup_left)
  have hdv : (a \ (vu ⊔ vv)) ⊓ vv = ⊥ :=
    le_bot_iff.mp (hcompl ▸ inf_le_inf_left _ le_sup_right)
  have hfix : (u * v) (a \ (vu ⊔ vv)) = a \ (vu ⊔ vv) := by
    change u (v (a \ (vu ⊔ vv))) = a \ (vu ⊔ vv)
    rw [hv.fixes_of_disjoint hdv, hu.fixes_of_disjoint hdu]
  have hsub : a \ (vu ⊔ vv) = ⊥ := by
    rw [← inf_idem (a \ (vu ⊔ vv)), ← hfix]
    nth_rw 2 [hfix]
    rw [← le_bot_iff]
    calc
      (u * v) (a \ (vu ⊔ vv)) ⊓ (a \ (vu ⊔ vv)) ≤ (u * v) a ⊓ a :=
        inf_le_inf ((u * v).monotone sdiff_le) sdiff_le
      _ = ⊥ := ha
  exact sdiff_eq_bot_iff.mp hsub

/-- Equation (3): `var([u, v]) ≤ var(u) ⊔ v(var(u))`. -/
theorem IsVar.comm_le {u v : B ≃o B} {vu w : B} (hu : IsVar u vu)
    (hw : IsVar (comm u v) w) : w ≤ vu ⊔ v vu := by
  have hcomm : comm u v = u * Papers.arxiv_math_0312472.conj u⁻¹ v := by
    simp [comm, Papers.arxiv_math_0312472.conj, mul_assoc]
  rw [hcomm] at hw
  exact hu.mul_le (hu.inv.conj) hw

/-- Automorphisms with disjoint variations commute. -/
theorem IsVar.commute_of_disjoint {u v : B ≃o B} {vu vv : B}
    (hu : IsVar u vu) (hv : IsVar v vv) (hdisj : vu ⊓ vv = ⊥) : u * v = v * u := by
  ext x
  have h3 : (x \ (vu ⊔ vv)) ⊓ vu = ⊥ :=
    le_bot_iff.mp (calc
      (x \ (vu ⊔ vv)) ⊓ vu ≤ (x \ (vu ⊔ vv)) ⊓ (vu ⊔ vv) := inf_le_inf_left _ le_sup_left
      _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left)
  have h4 : (x \ (vu ⊔ vv)) ⊓ vv = ⊥ :=
    le_bot_iff.mp (calc
      (x \ (vu ⊔ vv)) ⊓ vv ≤ (x \ (vu ⊔ vv)) ⊓ (vu ⊔ vv) := inf_le_inf_left _ le_sup_right
      _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left)
  have hx : x = (x ⊓ vu) ⊔ (x ⊓ vv) ⊔ (x \ (vu ⊔ vv)) := by
    rw [← inf_sup_left]
    exact (sup_inf_sdiff x (vu ⊔ vv)).symm
  have hu1 : u (x ⊓ vu) ≤ vu := by
    calc
      u (x ⊓ vu) ≤ u vu := u.monotone inf_le_right
      _ = vu := hu.apply_var
  have hv1 : v (x ⊓ vu) = x ⊓ vu :=
    hv.fixes_of_disjoint (le_bot_iff.mp (hdisj ▸ inf_le_inf_right vv inf_le_right))
  have hvu1 : v (u (x ⊓ vu)) = u (x ⊓ vu) :=
    hv.fixes_of_disjoint (le_bot_iff.mp (hdisj ▸ inf_le_inf_right vv hu1))
  have hv2 : v (x ⊓ vv) ≤ vv := by
    calc
      v (x ⊓ vv) ≤ v vv := v.monotone inf_le_right
      _ = vv := hv.apply_var
  have hu2 : u (x ⊓ vv) = x ⊓ vv :=
    hu.fixes_of_disjoint (le_bot_iff.mp (calc
      (x ⊓ vv) ⊓ vu ≤ vv ⊓ vu := inf_le_inf_right vu inf_le_right
      _ = vu ⊓ vv := inf_comm _ _
      _ = ⊥ := hdisj))
  have huv2 : u (v (x ⊓ vv)) = v (x ⊓ vv) :=
    hu.fixes_of_disjoint (le_bot_iff.mp (calc
      v (x ⊓ vv) ⊓ vu ≤ vv ⊓ vu := inf_le_inf_right vu hv2
      _ = vu ⊓ vv := inf_comm _ _
      _ = ⊥ := hdisj))
  have hu3 : u (x \ (vu ⊔ vv)) = x \ (vu ⊔ vv) := hu.fixes_of_disjoint h3
  have hv3 : v (x \ (vu ⊔ vv)) = x \ (vu ⊔ vv) := hv.fixes_of_disjoint h4
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [RelIso.mul_apply, map_sup, hv1, hvu1, hu2, huv2, hu3, hv3]

/-- For any automorphism with variation `v`, `fix(f) = vᶜ`. -/
theorem IsVar.isFix_compl {f : B ≃o B} {v : B} (hv : IsVar f v) : IsFix f vᶜ := by
  refine ⟨fun a ha => ?_, fun u hu => ?_⟩
  · rw [le_compl_iff_disjoint_right, disjoint_iff]
    by_contra hne
    obtain ⟨b, hb0, hbu, hbd⟩ := hv.exists_disjoint_of_le hne inf_le_right
    have hba : b ≤ a := hbu.trans inf_le_left
    have hfb : f b = b := ha b hba
    rw [hfb, inf_idem] at hbd
    exact hb0 hbd
  · exact hu (fun b hb => hv.fixes_of_le_compl hb)

/-- If `i ∣ m` with `0 < i`, then `var(f ^ m) ≤ var(f ^ i)`. -/
theorem IsVar.pow_le_of_dvd {f : B ≃o B} {i m : ℕ} (_hi : 0 < i) (him : i ∣ m)
    {vi vm : B} (hvi : IsVar (f ^ i) vi) (hvm : IsVar (f ^ m) vm) : vm ≤ vi := by
  rcases him with ⟨k, rfl⟩
  have hfix : ∀ a : B, a ⊓ vi = ⊥ → ((f ^ i) ^ k) a = a := by
    intro a ha
    clear hvm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, hvi.fixes_of_disjoint ha]
  apply hvm.var_le
  intro a ha
  have hdisj : (a \ vi) ⊓ vi = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left
  have hpow : (f ^ (i * k)) (a \ vi) = a \ vi := by
    rw [pow_mul]
    exact hfix (a \ vi) hdisj
  have hbot : a \ vi = ⊥ := by
    rw [← inf_idem (a \ vi), ← hpow]
    nth_rw 2 [hpow]
    rw [← le_bot_iff]
    calc
      (f ^ (i * k)) (a \ vi) ⊓ (a \ vi) ≤ (f ^ (i * k)) a ⊓ a :=
        inf_le_inf ((f ^ (i * k)).monotone sdiff_le) sdiff_le
      _ = ⊥ := ha
  exact sdiff_eq_bot_iff.mp hbot

/-- Proposition 2.3(a) / Lemma A.2(a) for any finite family of automorphisms whose supports
exist: if `0 ≠ a ≤ ⋀ i, var(g_i)`, there exists `0 ≠ b ≤ a` with `b ⊓ g_i(b) = ⊥` for all `i`. -/
theorem IsVar.exists_disjoint_of_le_fin {m : ℕ} {g : Fin m → B ≃o B} {vg : Fin m → B}
    (hvg : ∀ i, IsVar (g i) (vg i)) {a : B} (ha0 : a ≠ ⊥) (ha : ∀ i, a ≤ vg i) :
    ∃ b : B, b ≠ ⊥ ∧ b ≤ a ∧ ∀ i, b ⊓ g i b = ⊥ := by
  induction m with
  | zero =>
    exact ⟨a, ha0, le_rfl, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨b₀, hb₀0, hb₀a, hb₀d⟩ := ih (fun i => hvg i.castSucc) (fun i => ha i.castSucc)
    obtain ⟨b, hb0, hbb₀, hbd⟩ :=
      (hvg (Fin.last m)).exists_disjoint_of_le hb₀0 (hb₀a.trans (ha (Fin.last m)))
    refine ⟨b, hb0, hbb₀.trans hb₀a, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hbd
    · rw [← le_bot_iff]
      calc
        b ⊓ g j.castSucc b ≤ b₀ ⊓ g j.castSucc b₀ :=
          inf_le_inf hbb₀ ((g j.castSucc).monotone hbb₀)
        _ = ⊥ := hb₀d j

end SupportCalculus

/-! ### 5. Centralizer-Cover Lemma (Lemma A.1) -/

section CentralizerCover

variable {B : Type*} [BooleanAlgebra B]

private lemma commute_zpow {G : Type*} [Group G] {f h : G} (hf : h * f = f * h) (k : ℤ) :
    h * f ^ k = f ^ k * h :=
  (Commute.zpow_right (show Commute h f from hf) k).eq

private lemma centralizer_cover_two {f : B ≃o B} {k₀ k₁ : ℤ} {a b : B}
    (hdisj : (f ^ k₀) a ⊓ (f ^ k₁) a = ⊥) {h : B ≃o B} (hh : h * f = f * h)
    (hb0 : b ≠ ⊥) (_hba : b ≤ a) :
    ¬ ((f ^ k₀) b ⊔ (f ^ k₁) b ≤ h a) := by
  intro hle
  have h0 : (f ^ k₀) b ≤ h a := le_sup_left.trans hle
  have h1 : (f ^ k₁) b ≤ h a := le_sup_right.trans hle
  have h0' : b ≤ h ((f ^ (-k₀)) a) := by
    have := (f ^ (-k₀)).monotone h0
    have hinv : (f ^ (-k₀)) ((f ^ k₀) b) = b := by
      rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]
    have hcomm : (f ^ (-k₀)) (h a) = h ((f ^ (-k₀)) a) := by
      rw [← RelIso.mul_apply, ← commute_zpow hh (-k₀), RelIso.mul_apply]
    rwa [hinv, hcomm] at this
  have h1' : b ≤ h ((f ^ (-k₁)) a) := by
    have := (f ^ (-k₁)).monotone h1
    have hinv : (f ^ (-k₁)) ((f ^ k₁) b) = b := by
      rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]
    have hcomm : (f ^ (-k₁)) (h a) = h ((f ^ (-k₁)) a) := by
      rw [← RelIso.mul_apply, ← commute_zpow hh (-k₁), RelIso.mul_apply]
    rwa [hinv, hcomm] at this
  have hadisj : (f ^ (-k₀)) a ⊓ (f ^ (-k₁)) a = ⊥ := by
    apply (f ^ (k₀ + k₁)).injective
    rw [map_inf, (f ^ (k₀ + k₁)).map_bot]
    have e0 : (f ^ (k₀ + k₁)) ((f ^ (-k₀)) a) = (f ^ k₁) a := by
      rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel_comm]
    have e1 : (f ^ (k₀ + k₁)) ((f ^ (-k₁)) a) = (f ^ k₀) a := by
      rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel_right]
    rw [e0, e1, inf_comm]
    exact hdisj
  have hbot : b = ⊥ := by
    rw [← le_bot_iff]
    calc
      b ≤ h ((f ^ (-k₀)) a) ⊓ h ((f ^ (-k₁)) a) := le_inf h0' h1'
      _ = h ((f ^ (-k₀)) a ⊓ (f ^ (-k₁)) a) := (map_inf h _ _).symm
      _ = h ⊥ := by rw [hadisj]
      _ = ⊥ := h.map_bot
  exact hb0 hbot

private lemma restrict_disjoint_step {n : ℕ} {f : B ≃o B} {k : Fin (n + 2) → ℤ}
    {a : B} (hdisj : Pairwise (fun i j => (f ^ k i) a ⊓ (f ^ k j) a = ⊥))
    {h : B ≃o B} (hh : h * f = f * h) (j : Fin (n + 2)) :
    ∀ (m : ℕ), m ≤ n + 2 →
      ∀ (d₀ : B), d₀ ≠ ⊥ → d₀ ≤ a → (f ^ k j) d₀ ≤ h a →
        ∃ d : B, d ≠ ⊥ ∧ d ≤ d₀ ∧ (f ^ k j) d ≤ h a ∧
          ∀ i : Fin (n + 2), i.1 < m → i ≠ j → (f ^ k i) d ⊓ h a = ⊥ := by
  intro m
  induction m with
  | zero =>
    intro _ d₀ hd₀ hd₀a hj
    exact ⟨d₀, hd₀, le_rfl, hj, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm d₀ hd₀ hd₀a hj
    obtain ⟨d₁, hd₁0, hd₁d₀, hd₁j, hd₁prev⟩ :=
      ih (Nat.le_of_succ_le hm) d₀ hd₀ hd₀a hj
    by_cases hmj : m = j.1
    · refine ⟨d₁, hd₁0, hd₁d₀, hd₁j, fun i hi hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
      · exact hd₁prev i hilt hij
      · exfalso
        apply hij
        exact Fin.ext (hieq.trans hmj)
    · let i₀ : Fin (n + 2) := ⟨m, hm⟩
      have hi₀j : i₀ ≠ j := fun heq => hmj (congrArg Fin.val heq)
      have hnotle : ¬ ((f ^ k i₀) d₁ ⊔ (f ^ k j) d₁ ≤ h a) :=
        centralizer_cover_two (hdisj hi₀j) hh hd₁0 (hd₁d₀.trans hd₀a)
      have hnotle_i₀ : ¬ ((f ^ k i₀) d₁ ≤ h a) := fun hle =>
        hnotle (sup_le hle hd₁j)
      have hsdiff_ne : (f ^ k i₀) d₁ \ h a ≠ ⊥ :=
        sdiff_eq_bot_iff.not.mpr hnotle_i₀
      let d := (f ^ (-k i₀)) ((f ^ k i₀) d₁ \ h a)
      have hd0 : d ≠ ⊥ := fun hbot => hsdiff_ne (by
        have := congrArg (f ^ k i₀) hbot
        have hinv : (f ^ k i₀) d = (f ^ k i₀) d₁ \ h a := by
          dsimp [d]
          rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RelIso.one_apply]
        rwa [hinv, (f ^ k i₀).map_bot] at this)
      have hdd₁ : d ≤ d₁ := by
        have h1 : (f ^ k i₀) d₁ \ h a ≤ (f ^ k i₀) d₁ := sdiff_le (a := (f ^ k i₀) d₁) (b := h a)
        have h2 := (f ^ (-k i₀)).monotone h1
        have hinv : (f ^ (-k i₀)) ((f ^ k i₀) d₁) = d₁ := by
          rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]
        rwa [hinv] at h2
      have hdi₀ : (f ^ k i₀) d ⊓ h a = ⊥ := by
        have hinv : (f ^ k i₀) d = (f ^ k i₀) d₁ \ h a := by
          dsimp [d]
          rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RelIso.one_apply]
        rw [hinv]
        exact disjoint_iff.mp disjoint_sdiff_self_left
      refine ⟨d, hd0, hdd₁.trans hd₁d₀, ((f ^ k j).monotone hdd₁).trans hd₁j, fun i hi hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
      · rw [← le_bot_iff]
        calc
          (f ^ k i) d ⊓ h a ≤ (f ^ k i) d₁ ⊓ h a :=
            inf_le_inf_right _ ((f ^ k i).monotone hdd₁)
          _ = ⊥ := hd₁prev i hilt hij
      · have hieq' : i = i₀ := Fin.ext hieq
        subst hieq'
        exact hdi₀

/-- **Lemma A.1** (`lem:centralizer-cover`): If `f^(k_0)(a), ..., f^(k_n)(a)` are pairwise
disjoint, `h_1, ..., h_n ∈ Z(f)`, and `⊥ ≠ b ≤ a`, then
`⋁_{i=0}^n f^(k_i)(b) ≰ ⋁_{i=1}^n h_i(a)`. -/
theorem centralizer_cover {n : ℕ} {f : B ≃o B} {k : Fin (n + 1) → ℤ} {a b : B}
    (hdisj : Pairwise (fun i j => (f ^ k i) a ⊓ (f ^ k j) a = ⊥))
    {h : Fin n → B ≃o B} (hh : ∀ i, h i * f = f * h i)
    (hb0 : b ≠ ⊥) (hba : b ≤ a) :
    ¬ (Finset.univ.sup (fun i => (f ^ k i) b) ≤ Finset.univ.sup (fun i => h i a)) := by
  induction n generalizing b with
  | zero =>
    intro hle
    have h0 : (f ^ k 0) b ≤ Finset.univ.sup (fun i : Fin 0 => h i a) :=
      (Finset.le_sup (Finset.mem_univ (0 : Fin 1))).trans hle
    simp only [Finset.univ_eq_empty, Finset.sup_empty, le_bot_iff] at h0
    apply hb0
    apply (f ^ k 0).injective
    rwa [(f ^ k 0).map_bot]
  | succ n ih =>
    intro hle
    let S : B := Finset.univ.sup (fun i : Fin n => h i.castSucc a)
    let H : B := h (Fin.last n) a
    have hrhs : Finset.univ.sup (fun i : Fin (n + 1) => h i a) = S ⊔ H := by
      rw [Fin.univ_succAbove _ (Fin.last n), Finset.sup_cons, Finset.sup_map, sup_comm]
      simp only [Function.comp_def, Fin.succAboveEmb_apply, Fin.succAbove_last, S, H]
    rw [hrhs] at hle
    by_cases hex : ∃ j : Fin (n + 2), H ⊓ (f ^ k j) b ≠ ⊥
    · obtain ⟨j, hj⟩ := hex
      let d₀ := (f ^ (-k j)) (H ⊓ (f ^ k j) b)
      have hd₀0 : d₀ ≠ ⊥ := fun hbot => hj (by
        have := congrArg (f ^ k j) hbot
        have hinv : (f ^ k j) d₀ = H ⊓ (f ^ k j) b := by
          dsimp [d₀]
          rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RelIso.one_apply]
        rwa [hinv, (f ^ k j).map_bot] at this)
      have hd₀b : d₀ ≤ b := by
        have h1 : H ⊓ (f ^ k j) b ≤ (f ^ k j) b := inf_le_right
        have h2 := (f ^ (-k j)).monotone h1
        have hinv : (f ^ (-k j)) ((f ^ k j) b) = b := by
          rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]
        rwa [hinv] at h2
      have hd₀j : (f ^ k j) d₀ ≤ H := by
        have hinv : (f ^ k j) d₀ = H ⊓ (f ^ k j) b := by
          dsimp [d₀]
          rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RelIso.one_apply]
        rw [hinv]
        exact inf_le_left
      obtain ⟨d, hd0, hdd₀, _, hdi⟩ :=
        restrict_disjoint_step hdisj (hh (Fin.last n)) j (n + 2) le_rfl
          d₀ hd₀0 (hd₀b.trans hba) hd₀j
      have hdb : d ≤ b := hdd₀.trans hd₀b
      have hdisj' : Pairwise (fun i₁ i₂ : Fin (n + 1) =>
          (f ^ k (j.succAbove i₁)) a ⊓ (f ^ k (j.succAbove i₂)) a = ⊥) :=
        fun i₁ i₂ hne => hdisj ((Fin.succAbove_right_injective).ne hne)
      refine ih hdisj' (fun i => hh i.castSucc) hd0 (hdb.trans hba) ?_
      refine Finset.sup_le fun i _ => ?_
      have hi_ne : j.succAbove i ≠ j := Fin.succAbove_ne j i
      have hi_disj : (f ^ k (j.succAbove i)) d ⊓ H = ⊥ :=
        hdi (j.succAbove i) (j.succAbove i).isLt hi_ne
      have hi_le : (f ^ k (j.succAbove i)) d ≤ S ⊔ H := by
        calc
          (f ^ k (j.succAbove i)) d ≤ (f ^ k (j.succAbove i)) b :=
            (f ^ k (j.succAbove i)).monotone hdb
          _ ≤ Finset.univ.sup (fun i' => (f ^ k i') b) :=
            Finset.le_sup (f := fun i' => (f ^ k i') b) (Finset.mem_univ _)
          _ ≤ S ⊔ H := hle
      rw [← inf_eq_left.mpr hi_le, inf_sup_left, hi_disj, sup_bot_eq]
      exact inf_le_right
    · push Not at hex
      have hdisj' : Pairwise (fun i₁ i₂ : Fin (n + 1) =>
          (f ^ k i₁.castSucc) a ⊓ (f ^ k i₂.castSucc) a = ⊥) :=
        fun i₁ i₂ hne => hdisj (Fin.castSucc_injective _ |>.ne hne)
      refine ih hdisj' (fun i => hh i.castSucc) hb0 hba ?_
      refine Finset.sup_le fun i _ => ?_
      have hi_le : (f ^ k i.castSucc) b ≤ S ⊔ H :=
        (Finset.le_sup (f := fun i' => (f ^ k i') b) (Finset.mem_univ i.castSucc)).trans hle
      have hi_disj : (f ^ k i.castSucc) b ⊓ H = ⊥ := by
        rw [inf_comm]
        exact hex i.castSucc
      rw [← inf_eq_left.mpr hi_le, inf_sup_left, hi_disj, sup_bot_eq]
      exact inf_le_right

end CentralizerCover

end Papers.arxiv_math_0312472
