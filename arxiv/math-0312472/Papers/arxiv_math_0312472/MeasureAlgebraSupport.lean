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

public import Papers.arxiv_math_0312472.GroupSupport
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Measure Algebra Supports, Local Movement, and Chain Condition

This module establishes Proposition 2.3, local movement, Theorem 3.3, Corollary 3.4, and the
absence of strictly increasing `ω₁`-chains for `LebesgueMeasureAlgebra` (`ℳ`), `Aut(ℳ)`, and
`MPAut(ℳ)`.
-/

public section

namespace Papers.arxiv_math_0312472

open MeasureTheory Set
open scoped ENNReal unitInterval Cardinal

/-! ### 1. Existence of `var` and `fix` for `Aut(ℳ)` and `MPAut(ℳ)` -/

theorem exists_isVar_Aut (f : AutMeasureAlgebra) : ∃ v, IsVar f v :=
  exists_isVar_lebesgue f

theorem exists_isVar_MPAut (f : MPAutMeasureAlgebra) : ∃ v, IsVar f.1 v :=
  exists_isVar_lebesgue f.1

theorem exists_isFix_Aut (f : AutMeasureAlgebra) : ∃ w, IsFix f w :=
  ⟨(var f (exists_isVar_Aut f))ᶜ, (isVar_var f (exists_isVar_Aut f)).isFix_compl⟩

theorem exists_isFix_MPAut (f : MPAutMeasureAlgebra) : ∃ w, IsFix f.1 w :=
  ⟨(var f.1 (exists_isVar_MPAut f))ᶜ, (isVar_var f.1 (exists_isVar_MPAut f)).isFix_compl⟩

/-! ### 2. Proposition 2.3(a) for `Aut(ℳ)` and `MPAut(ℳ)` -/

/-- **Proposition 2.3(a)** (`prop:support-properties`) for `Aut(ℳ)`. -/
theorem prop23a_Aut {m : ℕ} (g : Fin m → AutMeasureAlgebra) {a : LebesgueMeasureAlgebra}
    (ha0 : a ≠ ⊥) (ha : ∀ i, a ≤ var (g i) (exists_isVar_Aut (g i))) :
    ∃ b : LebesgueMeasureAlgebra, b ≠ ⊥ ∧ b ≤ a ∧ ∀ i, b ⊓ (g i) b = ⊥ :=
  IsVar.exists_disjoint_of_le_fin (fun i => isVar_var (g i) (exists_isVar_Aut (g i))) ha0 ha

/-- **Proposition 2.3(a)** (`prop:support-properties`) for `MPAut(ℳ)`. -/
theorem prop23a_MPAut {m : ℕ} (g : Fin m → MPAutMeasureAlgebra) {a : LebesgueMeasureAlgebra}
    (ha0 : a ≠ ⊥) (ha : ∀ i, a ≤ var (g i).1 (exists_isVar_MPAut (g i))) :
    ∃ b : LebesgueMeasureAlgebra, b ≠ ⊥ ∧ b ≤ a ∧ ∀ i, b ⊓ (g i).1 b = ⊥ :=
  IsVar.exists_disjoint_of_le_fin (fun i => isVar_var (g i).1 (exists_isVar_MPAut (g i))) ha0 ha

/-! ### 3. Proposition 2.3(b) for `MPAut(ℳ)` and `Aut(ℳ)` -/

section IntervalCyclicShift

private noncomputable def cyclicShiftFun (δ M₁ : ℝ) (y : ℝ) : ℝ :=
  if y < M₁ then y + δ else y - M₁

private noncomputable def cyclicShiftInv (δ M₁ : ℝ) (y : ℝ) : ℝ :=
  if y < δ then y + M₁ else y - δ

private lemma measurable_cyclicShiftFun (δ M₁ : ℝ) : Measurable (cyclicShiftFun δ M₁) :=
  Measurable.ite measurableSet_Iio (measurable_id.add_const δ) (measurable_id.sub_const M₁)

private lemma measurable_cyclicShiftInv (δ M₁ : ℝ) : Measurable (cyclicShiftInv δ M₁) :=
  Measurable.ite measurableSet_Iio (measurable_id.add_const M₁) (measurable_id.sub_const δ)

private lemma cyclicShiftFun_mem_Ico {L δ M₁ y : ℝ} (hδ : 0 < δ) (hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) (hy : y ∈ Set.Ico 0 L) :
    cyclicShiftFun δ M₁ y ∈ Set.Ico 0 L := by
  dsimp [cyclicShiftFun]
  split_ifs with h
  · exact ⟨by linarith [hy.1], by linarith⟩
  · exact ⟨by linarith, by linarith [hy.2]⟩

private lemma cyclicShiftInv_mem_Ico {L δ M₁ y : ℝ} (hδ : 0 < δ) (hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) (hy : y ∈ Set.Ico 0 L) :
    cyclicShiftInv δ M₁ y ∈ Set.Ico 0 L := by
  dsimp [cyclicShiftInv]
  split_ifs with h
  · exact ⟨by linarith [hy.1], by linarith⟩
  · exact ⟨by linarith, by linarith [hy.2]⟩

private lemma cyclicShiftInv_left_inv {L δ M₁ y : ℝ} (_hδ : 0 < δ) (_hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) (hy : y ∈ Set.Ico 0 L) :
    cyclicShiftInv δ M₁ (cyclicShiftFun δ M₁ y) = y := by
  dsimp [cyclicShiftFun, cyclicShiftInv]
  split_ifs with h1 h2 h3
  · exfalso; linarith [hy.1]
  · linarith
  · linarith
  · exfalso; linarith [hy.2]

private lemma cyclicShiftFun_right_inv {L δ M₁ y : ℝ} (_hδ : 0 < δ) (_hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) (hy : y ∈ Set.Ico 0 L) :
    cyclicShiftFun δ M₁ (cyclicShiftInv δ M₁ y) = y := by
  dsimp [cyclicShiftFun, cyclicShiftInv]
  split_ifs with h1 h2 h3
  · exfalso; linarith [hy.1]
  · linarith
  · linarith
  · exfalso; linarith [hy.2]

private noncomputable def cyclicShiftEquiv {L δ M₁ : ℝ} (hδ : 0 < δ) (hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) : Set.Ico 0 L ≃ᵐ Set.Ico 0 L where
  toFun y := ⟨cyclicShiftFun δ M₁ y.1, cyclicShiftFun_mem_Ico hδ hM₁ hsum y.2⟩
  invFun y := ⟨cyclicShiftInv δ M₁ y.1, cyclicShiftInv_mem_Ico hδ hM₁ hsum y.2⟩
  left_inv y := Subtype.ext (cyclicShiftInv_left_inv hδ hM₁ hsum y.2)
  right_inv y := Subtype.ext (cyclicShiftFun_right_inv hδ hM₁ hsum y.2)
  measurable_toFun := ((measurable_cyclicShiftFun δ M₁).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_cyclicShiftInv δ M₁).comp measurable_subtype_coe).subtype_mk

private lemma measurePreserving_cyclicShiftEquiv {L δ M₁ : ℝ} (hδ : 0 < δ) (hM₁ : 0 < M₁)
    (hsum : M₁ + δ = L) :
    MeasurePreserving (cyclicShiftEquiv hδ hM₁ hsum)
      ((volume : Measure ℝ).comap Subtype.val)
      ((volume : Measure ℝ).comap Subtype.val) := by
  let s := cyclicShiftEquiv hδ hM₁ hsum
  refine ⟨s.measurable, ?_⟩
  ext U hU
  rw [Measure.map_apply s.measurable hU]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ico 0 L → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  rw [hemb.comap_apply, hemb.comap_apply]
  let U' : Set ℝ := Subtype.val '' U
  have hU'_sub : U' ⊆ Set.Ico 0 L := Subtype.coe_image_subset _ _
  have hU'_meas : MeasurableSet U' := hemb.measurableSet_image.mpr hU
  let V₁ : Set ℝ := U' ∩ Set.Ico δ L
  let V₂ : Set ℝ := U' ∩ Set.Ico 0 δ
  have hV₁_meas : MeasurableSet V₁ := hU'_meas.inter measurableSet_Ico
  have hV₂_meas : MeasurableSet V₂ := hU'_meas.inter measurableSet_Ico
  have hpre_eq : Subtype.val '' (s ⁻¹' U) =
      ((fun x : ℝ => x + δ) ⁻¹' V₁) ∪ ((fun x : ℝ => x - M₁) ⁻¹' V₂) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, hxs, rfl⟩
      let y := s ⟨x, hx⟩
      have hyU : y ∈ U := hxs
      have hy_val : y.1 = cyclicShiftFun δ M₁ x := rfl
      have hyU' : y.1 ∈ U' := ⟨y, hyU, rfl⟩
      dsimp [cyclicShiftFun] at hy_val
      by_cases hlt : x < M₁
      · simp only [hlt, ↓reduceIte] at hy_val
        left
        refine ⟨?_, ⟨by linarith [hx.1], by linarith⟩⟩
        change x + δ ∈ U'
        rwa [← hy_val]
      · simp only [hlt, ↓reduceIte] at hy_val
        right
        refine ⟨?_, ⟨by linarith, by linarith [hx.2]⟩⟩
        change x - M₁ ∈ U'
        rwa [← hy_val]
    · rintro (⟨hU1, hx_ico⟩ | ⟨hU2, hx_ico⟩)
      · have hx_sub : x ∈ Set.Ico 0 L := ⟨by linarith [hx_ico.1], by linarith [hx_ico.2]⟩
        have hlt : x < M₁ := by linarith [hx_ico.2]
        refine ⟨⟨x, hx_sub⟩, ?_, rfl⟩
        rcases hU1 with ⟨y, hyU, hy_eq⟩
        have hs_eq : s ⟨x, hx_sub⟩ = y := Subtype.ext (by
          change cyclicShiftFun δ M₁ x = y.1
          dsimp [cyclicShiftFun]
          simp only [hlt, ↓reduceIte, hy_eq])
        rwa [Set.mem_preimage, hs_eq]
      · have hx_sub : x ∈ Set.Ico 0 L := ⟨by linarith [hx_ico.1], by linarith [hx_ico.2]⟩
        have hge : ¬ (x < M₁) := by linarith [hx_ico.1]
        refine ⟨⟨x, hx_sub⟩, ?_, rfl⟩
        rcases hU2 with ⟨y, hyU, hy_eq⟩
        have hs_eq : s ⟨x, hx_sub⟩ = y := Subtype.ext (by
          change cyclicShiftFun δ M₁ x = y.1
          dsimp [cyclicShiftFun]
          simp only [hge, ↓reduceIte, hy_eq])
        rwa [Set.mem_preimage, hs_eq]
  have hdisj_pre : Disjoint ((fun x : ℝ => x + δ) ⁻¹' V₁) ((fun x : ℝ => x - M₁) ⁻¹' V₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : x + δ < L := hx1.2.2
    have h2 : 0 ≤ x - M₁ := hx2.2.1
    linarith
  have hdisj_V : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2.1, hx2.2.2]
  have hcov_V : V₁ ∪ V₂ = U' := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      have hx_ico := hU'_sub hx
      by_cases hxd : x < δ
      · right; exact ⟨hx, hx_ico.1, hxd⟩
      · left; exact ⟨hx, le_of_not_gt hxd, hx_ico.2⟩
  have hmeas_pre1 : MeasurableSet ((fun x : ℝ => x + δ) ⁻¹' V₁) :=
    hV₁_meas.preimage (measurable_id.add_const δ)
  have hmeas_pre2 : MeasurableSet ((fun x : ℝ => x - M₁) ⁻¹' V₂) :=
    hV₂_meas.preimage (measurable_id.sub_const M₁)
  rw [hpre_eq, measure_union hdisj_pre hmeas_pre2]
  have hv1 : volume ((fun x : ℝ => x + δ) ⁻¹' V₁) = volume V₁ :=
    (measurePreserving_add_right (volume : Measure ℝ) δ).measure_preimage
      hV₁_meas.nullMeasurableSet
  have hv2 : volume ((fun x : ℝ => x - M₁) ⁻¹' V₂) = volume V₂ := by
    have heq_sub : (fun x : ℝ => x - M₁) = (fun x : ℝ => x + (-M₁)) := by
      ext x; ring
    rw [heq_sub]
    exact (measurePreserving_add_right (volume : Measure ℝ) (-M₁)).measure_preimage
      hV₂_meas.nullMeasurableSet
  rw [hv1, hv2, ← measure_union hdisj_V hV₂_meas, hcov_V]

end IntervalCyclicShift

section ExtendEquivById

private lemma measurable_subtype_val_unitInterval :
    Measurable (Subtype.val : unitInterval → ℝ) :=
  measurable_subtype_coe

private noncomputable def extendEquivToAmbient {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (τ_A : A ≃ᵐ A) : Ω ≃ᵐ Ω where
  toFun x := if hx : x ∈ A then (τ_A ⟨x, hx⟩).1 else x
  invFun x := if hx : x ∈ A then (τ_A.symm ⟨x, hx⟩).1 else x
  left_inv x := by
    by_cases hx : x ∈ A
    · have hmem : (τ_A ⟨x, hx⟩).1 ∈ A := (τ_A ⟨x, hx⟩).2
      simp only [hx, ↓reduceDIte, hmem, Subtype.coe_eta, MeasurableEquiv.symm_apply_apply]
    · simp [hx]
  right_inv x := by
    by_cases hx : x ∈ A
    · have hmem : (τ_A.symm ⟨x, hx⟩).1 ∈ A := (τ_A.symm ⟨x, hx⟩).2
      simp only [hx, ↓reduceDIte, hmem, Subtype.coe_eta, MeasurableEquiv.apply_symm_apply]
    · simp [hx]
  measurable_toFun :=
    Measurable.dite (f := fun a : A => (τ_A a).1) (measurable_subtype_coe.comp τ_A.measurable)
      (g := (Subtype.val : (Aᶜ : Set Ω) → Ω)) measurable_subtype_coe hA
  measurable_invFun :=
    Measurable.dite (f := fun a : A => (τ_A.symm a).1)
      (measurable_subtype_coe.comp τ_A.symm.measurable)
      (g := (Subtype.val : (Aᶜ : Set Ω) → Ω)) measurable_subtype_coe hA

private lemma extendEquivToAmbient_apply_of_mem {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (τ_A : A ≃ᵐ A) {x : Ω} (hx : x ∈ A) :
    extendEquivToAmbient hA τ_A x = (τ_A ⟨x, hx⟩).1 := by
  dsimp [extendEquivToAmbient]
  simp [hx]

private lemma extendEquivToAmbient_apply_of_notMem {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (τ_A : A ≃ᵐ A) {x : Ω} (hx : x ∉ A) :
    extendEquivToAmbient hA τ_A x = x := by
  dsimp [extendEquivToAmbient]
  simp [hx]

private lemma measurePreserving_extendEquivToAmbient {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (τ_A : A ≃ᵐ A)
    (hτ : MeasurePreserving τ_A (μ.comap Subtype.val) (μ.comap Subtype.val)) :
    MeasurePreserving (extendEquivToAmbient hA τ_A) μ μ := by
  let τ := extendEquivToAmbient hA τ_A
  refine ⟨τ.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply τ.measurable hB]
  have hpre_split : τ ⁻¹' B = (τ ⁻¹' B ∩ A) ∪ (τ ⁻¹' B ∩ Aᶜ) := by
    ext x
    by_cases hx : x ∈ A <;> simp
  have hB_split : B = (B ∩ A) ∪ (B ∩ Aᶜ) := by
    ext x
    by_cases hx : x ∈ A <;> simp
  have hdisj1 : Disjoint (τ ⁻¹' B ∩ A) (τ ⁻¹' B ∩ Aᶜ) :=
    Disjoint.mono inf_le_right inf_le_right disjoint_compl_right
  have hdisj2 : Disjoint (B ∩ A) (B ∩ Aᶜ) :=
    Disjoint.mono inf_le_right inf_le_right disjoint_compl_right
  have hAc_eq : τ ⁻¹' B ∩ Aᶜ = B ∩ Aᶜ := by
    ext x
    constructor
    · rintro ⟨hxB, hxA⟩
      have hτx : τ x = x := extendEquivToAmbient_apply_of_notMem hA τ_A hxA
      exact ⟨by rwa [Set.mem_preimage, hτx] at hxB, hxA⟩
    · rintro ⟨hxB, hxA⟩
      have hτx : τ x = x := extendEquivToAmbient_apply_of_notMem hA τ_A hxA
      exact ⟨by change τ x ∈ B; rwa [hτx], hxA⟩
  have hemb : MeasurableEmbedding (Subtype.val : A → Ω) :=
    MeasurableEmbedding.subtype_coe hA
  have himage_pre : Subtype.val '' (τ_A ⁻¹' (Subtype.val ⁻¹' B)) = τ ⁻¹' B ∩ A := by
    ext x
    constructor
    · rintro ⟨⟨x, hxA⟩, hxpre, rfl⟩
      refine ⟨?_, hxA⟩
      change τ x ∈ B
      rw [extendEquivToAmbient_apply_of_mem hA τ_A hxA]
      exact hxpre
    · rintro ⟨hxB, hxA⟩
      refine ⟨⟨x, hxA⟩, ?_, rfl⟩
      change (τ_A ⟨x, hxA⟩).1 ∈ B
      rw [← extendEquivToAmbient_apply_of_mem hA τ_A hxA]
      exact hxB
  have himage_B : Subtype.val '' (Subtype.val ⁻¹' B : Set A) = B ∩ A := by
    ext x; constructor
    · rintro ⟨⟨x, hxA⟩, hxB, rfl⟩; exact ⟨hxB, hxA⟩
    · rintro ⟨hxB, hxA⟩; exact ⟨⟨x, hxA⟩, hxB, rfl⟩
  have hmeas_BA : μ (τ ⁻¹' B ∩ A) = μ (B ∩ A) := by
    rw [← himage_pre, ← himage_B, ← hemb.comap_apply, ← hemb.comap_apply]
    have hpre_meas : MeasurableSet (Subtype.val ⁻¹' B : Set A) := hB.preimage measurable_subtype_coe
    rw [← hτ.measure_preimage hpre_meas.nullMeasurableSet]
  rw [hpre_split, measure_union hdisj1 ((hB.preimage τ.measurable).inter hA.compl),
    hAc_eq, hmeas_BA, ← measure_union hdisj2 (hB.inter hA.compl), ← hB_split]

end ExtendEquivById

private noncomputable def measurePreservingEquivToMPAut
    (τ : unitInterval ≃ᵐ unitInterval)
    (hτ_mp : MeasurePreserving τ (volume : Measure unitInterval) (volume : Measure unitInterval))
    (hτ_inv_mp : MeasurePreserving τ.symm (volume : Measure unitInterval)
      (volume : Measure unitInterval)) : MPAutMeasureAlgebra :=
  let hτ_hom := MeasureAlgebraHom.ofMeasurePreserving hτ_mp
  let hτ_inv_hom := MeasureAlgebraHom.ofMeasurePreserving hτ_inv_mp
  have hleft : ∀ q, hτ_hom (hτ_inv_hom q) = q := fun q => by
    induction q using MeasureAlgebra.ind with
    | _ B hB =>
      change MeasureAlgebra.mk volume (τ ⁻¹' (τ.symm ⁻¹' B)) _ = MeasureAlgebra.mk volume B hB
      rw [MeasureAlgebra.mk_eq_mk_iff]
      have heq : τ ⁻¹' (τ.symm ⁻¹' B) = B := by ext x; simp
      rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty]
  have hright : ∀ q, hτ_inv_hom (hτ_hom q) = q := fun q => by
    induction q using MeasureAlgebra.ind with
    | _ B hB =>
      change MeasureAlgebra.mk volume (τ.symm ⁻¹' (τ ⁻¹' B)) _ = MeasureAlgebra.mk volume B hB
      rw [MeasureAlgebra.mk_eq_mk_iff]
      have heq : τ.symm ⁻¹' (τ ⁻¹' B) = B := by ext x; simp
      rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty]
  let f_aut : AutMeasureAlgebra :=
    { toFun := hτ_inv_hom
      invFun := hτ_hom
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {q₁ q₂} =>
        ⟨fun hle => by
          have h1 : hτ_hom (hτ_inv_hom q₁) ≤ hτ_hom (hτ_inv_hom q₂) :=
            OrderHomClass.monotone hτ_hom hle
          rwa [hleft q₁, hleft q₂] at h1,
         fun hle => OrderHomClass.monotone hτ_inv_hom hle⟩ }
  ⟨f_aut, mem_MPAutMeasureAlgebra_iff.mpr fun q => hτ_inv_hom.measure_map q⟩

private lemma measurePreservingEquivToMPAut_apply_mk
    (τ : unitInterval ≃ᵐ unitInterval)
    (hτ_mp : MeasurePreserving τ (volume : Measure unitInterval) (volume : Measure unitInterval))
    (hτ_inv_mp : MeasurePreserving τ.symm (volume : Measure unitInterval)
      (volume : Measure unitInterval))
    (B : Set unitInterval) (hB : MeasurableSet B) :
    (measurePreservingEquivToMPAut τ hτ_mp hτ_inv_mp).1 (MeasureAlgebra.mk volume B hB) =
      MeasureAlgebra.mk volume (τ '' B) ((hτ_inv_mp.measurable hB).congr (by
        ext x
        constructor
        · intro hx; exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simp [hy])) := by
  change MeasureAlgebra.mk volume (τ.symm ⁻¹' B) (hτ_inv_mp.measurable hB) = _
  congr 1
  ext x
  constructor
  · intro hx; exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩; simp [hy]

private def cyclicPartitionInterval (δ : ℝ) (k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)

private def cyclicPartitionSet {A : Set unitInterval} {L : ℝ} (e : A ≃ᵐ Set.Ico 0 L)
    (δ : ℝ) (k : ℕ) : Set unitInterval :=
  Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' cyclicPartitionInterval δ k))

private lemma cyclicPartitionSet_measurable {A : Set unitInterval} (hA : MeasurableSet A)
    {L : ℝ} (e : A ≃ᵐ Set.Ico 0 L) (δ : ℝ) (k : ℕ) :
    MeasurableSet (cyclicPartitionSet e δ k) :=
  (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr
    ((measurableSet_Ico.preimage measurable_subtype_coe).preimage e.measurable)

private lemma cyclicPartitionSet_subset {A : Set unitInterval} {L : ℝ}
    (e : A ≃ᵐ Set.Ico 0 L) (δ : ℝ) (k : ℕ) :
    cyclicPartitionSet e δ k ⊆ A :=
  Subtype.coe_image_subset A _

private lemma cyclicPartitionSet_disjoint {A : Set unitInterval} {L : ℝ}
    (e : A ≃ᵐ Set.Ico 0 L) {δ : ℝ} (hδ_pos : 0 < δ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (cyclicPartitionSet e δ k₁) (cyclicPartitionSet e δ k₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨x₁, hx₁⟩, hx₁J, rfl⟩ ⟨⟨x₂, hx₂⟩, hx₂J, heq⟩
  have hsub : (⟨x₁, hx₁⟩ : A) = ⟨x₂, hx₂⟩ := Subtype.ext heq.symm
  rw [← hsub] at hx₂J
  change (e ⟨x₁, hx₁⟩).1 ∈ cyclicPartitionInterval δ k₁ at hx₁J
  change (e ⟨x₁, hx₁⟩).1 ∈ cyclicPartitionInterval δ k₂ at hx₂J
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle1 : (((k₁ + 1 : ℕ) : ℝ) * δ) ≤ (k₂ : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hlt)) hδ_pos.le
    linarith [hx₁J.2, hx₂J.1]
  · have hle2 : (((k₂ + 1 : ℕ) : ℝ) * δ) ≤ (k₁ : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hgt)) hδ_pos.le
    linarith [hx₂J.2, hx₁J.1]

private lemma cyclicPartitionSet_iUnion {A : Set unitInterval} {L : ℝ}
    (e : A ≃ᵐ Set.Ico 0 L) {δ : ℝ} (hδ_pos : 0 < δ) {m : ℕ}
    (hL_eq : (m : ℝ) * δ = L) :
    (⋃ k : Fin m, cyclicPartitionSet e δ k.1) = A := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    exact cyclicPartitionSet_subset e δ k.1 hxk
  · intro hxA
    have hy_ico := (e ⟨x, hxA⟩).2
    have hdiv0 : 0 ≤ (e ⟨x, hxA⟩).1 / δ := div_nonneg hy_ico.1 hδ_pos.le
    have hdivm : (e ⟨x, hxA⟩).1 / δ < (m : ℝ) := by
      rw [div_lt_iff₀ hδ_pos, hL_eq]
      exact hy_ico.2
    have hk_lt : Nat.floor ((e ⟨x, hxA⟩).1 / δ) < m := (Nat.floor_lt hdiv0).mpr hdivm
    refine Set.mem_iUnion.mpr ⟨⟨Nat.floor ((e ⟨x, hxA⟩).1 / δ), hk_lt⟩, ⟨⟨x, hxA⟩, ?_, rfl⟩⟩
    change (e ⟨x, hxA⟩).1 ∈ cyclicPartitionInterval δ (Nat.floor ((e ⟨x, hxA⟩).1 / δ))
    refine ⟨(le_div_iff₀ hδ_pos).mp (Nat.floor_le hdiv0), ?_⟩
    have hlt1 : (e ⟨x, hxA⟩).1 / δ < (Nat.floor ((e ⟨x, hxA⟩).1 / δ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlt2 := (div_lt_iff₀ hδ_pos).mp hlt1
    rw [Nat.cast_add, Nat.cast_one]
    exact hlt2

private lemma prop23b_MPAut_of_equiv {n : ℕ} (hn : 1 ≤ n)
    {A : Set unitInterval} (hA : MeasurableSet A)
    {L δ M₁ : ℝ} (hδ_pos : 0 < δ) (hM₁_pos : 0 < M₁)
    {m : ℕ} (hm : m = n + 2)
    (hL_eq : (m : ℝ) * δ = L) (hsum : M₁ + δ = L)
    (hM₁_eq : ((m - 1 : ℕ) : ℝ) * δ = M₁)
    (e : A ≃ᵐ Set.Ico 0 L)
    (he : MeasurePreserving e ((volume : Measure unitInterval).comap Subtype.val)
      ((volume : Measure ℝ).comap Subtype.val))
    (hesymm : MeasurePreserving e.symm ((volume : Measure ℝ).comap Subtype.val)
      ((volume : Measure unitInterval).comap Subtype.val)) :
    ∃ h : MPAutMeasureAlgebra, ∃ c : LebesgueMeasureAlgebra,
      c ≠ ⊥ ∧ c ≤ MeasureAlgebra.mk volume A hA ∧
      var h.1 (exists_isVar_MPAut h) = MeasureAlgebra.mk volume A hA ∧
      Pairwise (fun i j : Fin (n + 1) => (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) ∧
      h ^ n ≠ 1 := by
  classical
  let s := cyclicShiftEquiv hδ_pos hM₁_pos hsum
  have hs_mp : MeasurePreserving s ((volume : Measure ℝ).comap Subtype.val)
      ((volume : Measure ℝ).comap Subtype.val) :=
    measurePreserving_cyclicShiftEquiv hδ_pos hM₁_pos hsum
  let τ_A : A ≃ᵐ A := (e.trans s).trans e.symm
  have hτ_A_mp : MeasurePreserving τ_A ((volume : Measure unitInterval).comap Subtype.val)
      ((volume : Measure unitInterval).comap Subtype.val) :=
    (hesymm.comp hs_mp).comp he
  let τ : unitInterval ≃ᵐ unitInterval := extendEquivToAmbient hA τ_A
  have hτ_mp :
      MeasurePreserving τ (volume : Measure unitInterval) (volume : Measure unitInterval) :=
    measurePreserving_extendEquivToAmbient hA τ_A hτ_A_mp
  have hτ_inv_mp :
      MeasurePreserving τ.symm (volume : Measure unitInterval)
        (volume : Measure unitInterval) := by
    refine ⟨τ.symm.measurable, ?_⟩
    ext U hU
    rw [Measure.map_apply τ.symm.measurable hU]
    have hpre : τ.symm ⁻¹' U = τ '' U := τ.preimage_symm U
    have hmem_pre : τ ⁻¹' (τ '' U) = U := τ.preimage_image U
    have hmeas_τU : MeasurableSet (τ '' U) := by
      rw [← hpre]
      exact hU.preimage τ.symm.measurable
    rw [hpre, ← hτ_mp.measure_preimage hmeas_τU.nullMeasurableSet, hmem_pre]
  let h : MPAutMeasureAlgebra := measurePreservingEquivToMPAut τ hτ_mp hτ_inv_mp
  have hf_mk : ∀ (B : Set unitInterval) (hB : MeasurableSet B),
      h.1 (MeasureAlgebra.mk volume B hB) =
        MeasureAlgebra.mk volume (τ '' B) ((hτ_inv_mp.measurable hB).congr (by
          ext x; constructor
          · intro hx; exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
          · rintro ⟨y, hy, rfl⟩; simp [hy])) :=
    fun B hB => measurePreservingEquivToMPAut_apply_mk τ hτ_mp hτ_inv_mp B hB
  have hAp_cov : (⋃ k : Fin m, cyclicPartitionSet e δ k.1) = A :=
    cyclicPartitionSet_iUnion e hδ_pos hL_eq
  have hτ_step : ∀ k : Fin m,
      τ '' cyclicPartitionSet e δ k.1 ⊆ cyclicPartitionSet e δ ((k.1 + 1) % m) := by
    rintro ⟨k, hk⟩ _ ⟨x, ⟨⟨x₀, hx₀⟩, hyJ, rfl⟩, rfl⟩
    rw [extendEquivToAmbient_apply_of_mem hA τ_A hx₀]
    refine ⟨e.symm (s (e ⟨x₀, hx₀⟩)), ?_, rfl⟩
    change (e (e.symm (s (e ⟨x₀, hx₀⟩)))).1 ∈ cyclicPartitionInterval δ ((k + 1) % m)
    rw [e.apply_symm_apply]
    change cyclicShiftFun δ M₁ (e ⟨x₀, hx₀⟩).1 ∈ cyclicPartitionInterval δ ((k + 1) % m)
    change (e ⟨x₀, hx₀⟩).1 ∈ cyclicPartitionInterval δ k at hyJ
    dsimp [cyclicShiftFun]
    have hk_succ : k + 1 ≤ m := hk
    rcases Nat.lt_or_eq_of_le hk_succ with hlt_m | heq_m
    · have hk_mod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hlt_m
      have hk_le : k + 1 ≤ m - 1 := by omega
      have hlt_M₁ : (e ⟨x₀, hx₀⟩).1 < M₁ := by
        have h1 : (((k + 1 : ℕ) : ℝ) * δ) ≤ ((m - 1 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hδ_pos.le
        exact hyJ.2.trans_le (h1.trans_eq hM₁_eq)
      simp only [hlt_M₁, ↓reduceIte, hk_mod]
      refine ⟨?_, ?_⟩
      · have h1 : (((k + 1 : ℕ) : ℝ) * δ) = (k : ℝ) * δ + δ := by push_cast; ring
        linarith [hyJ.1]
      · have h2 : (((k + 1 + 1 : ℕ) : ℝ) * δ) = (((k + 1 : ℕ) : ℝ) * δ) + δ := by
          push_cast; ring
        linarith [hyJ.2]
    · have hk_eq : k = m - 1 := by omega
      have hk_mod : (k + 1) % m = 0 := by rw [heq_m, Nat.mod_self]
      have hge_M₁ : ¬ ((e ⟨x₀, hx₀⟩).1 < M₁) := by
        rw [not_lt]
        have h1 : M₁ = (k : ℝ) * δ := by rw [← hM₁_eq, hk_eq]
        rw [h1]
        exact hyJ.1
      simp only [hge_M₁, ↓reduceIte, hk_mod]
      have hyL : (e ⟨x₀, hx₀⟩).1 < L := (e ⟨x₀, hx₀⟩).2.2
      change (e ⟨x₀, hx₀⟩).1 - M₁ ∈ Set.Ico (((0 : ℕ) : ℝ) * δ) (((0 + 1 : ℕ) : ℝ) * δ)
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
      refine ⟨?_, ?_⟩
      · linarith [not_lt.mp hge_M₁]
      · linarith [hyL, hsum]
  have hvar_h_eq : IsVar h.1 (MeasureAlgebra.mk volume A hA) := by
    refine ⟨fun q hq => ?_, fun U hU => ?_⟩
    · induction q using MeasureAlgebra.ind with
      | _ B hB =>
        change h.1 (MeasureAlgebra.mk volume B hB) ⊓ MeasureAlgebra.mk volume B hB = ⊥ at hq
        rw [hf_mk B hB, ← MeasureAlgebra.mk_inter, MeasureAlgebra.mk_eq_bot_iff] at hq
        rw [MeasureAlgebra.mk_le_mk_iff]
        refine measure_mono_null (fun x ⟨hxB, hxA⟩ => ?_) hq
        refine ⟨⟨x, hxB, ?_⟩, hxB⟩
        exact extendEquivToAmbient_apply_of_notMem hA τ_A hxA
    · induction U using MeasureAlgebra.ind with
      | _ V hV =>
        have hk_le : ∀ k : Fin m,
            (volume : Measure unitInterval) (cyclicPartitionSet e δ k.1 \ V) = 0 := by
          intro k
          have hle_mk : MeasureAlgebra.mk volume (cyclicPartitionSet e δ k.1)
              (cyclicPartitionSet_measurable hA e δ k.1) ≤ MeasureAlgebra.mk volume V hV := by
            apply hU
            change h.1 (MeasureAlgebra.mk volume (cyclicPartitionSet e δ k.1)
              (cyclicPartitionSet_measurable hA e δ k.1)) ⊓
              MeasureAlgebra.mk volume (cyclicPartitionSet e δ k.1)
                (cyclicPartitionSet_measurable hA e δ k.1) = ⊥
            rw [hf_mk (cyclicPartitionSet e δ k.1) (cyclicPartitionSet_measurable hA e δ k.1),
              ← MeasureAlgebra.mk_inter, MeasureAlgebra.mk_eq_bot_iff]
            have hne_mod : (k.1 + 1) % m ≠ k.1 := by
              have hk_succ : k.1 + 1 ≤ m := k.2
              rcases Nat.lt_or_eq_of_le hk_succ with hlt_m | heq_m
              · rw [Nat.mod_eq_of_lt hlt_m]; omega
              · rw [heq_m, Nat.mod_self]; omega
            have hempty : τ '' cyclicPartitionSet e δ k.1 ∩ cyclicPartitionSet e δ k.1 = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro x ⟨hx1, hx2⟩
              exact Set.disjoint_left.mp
                (cyclicPartitionSet_disjoint e hδ_pos hne_mod) (hτ_step k hx1) hx2
            rw [hempty, measure_empty]
          exact MeasureAlgebra.mk_le_mk_iff.mp hle_mk
        rw [MeasureAlgebra.mk_le_mk_iff]
        have hsub_union : A \ V ⊆ ⋃ k : Fin m, (cyclicPartitionSet e δ k.1 \ V) := by
          intro x ⟨hxA, hxV⟩
          rw [← hAp_cov] at hxA
          rcases Set.mem_iUnion.mp hxA with ⟨k, hxk⟩
          exact Set.mem_iUnion.mpr ⟨k, hxk, hxV⟩
        refine measure_mono_null hsub_union ?_
        rw [measure_iUnion_null_iff]
        exact hk_le
  have hvar_h : var h.1 (exists_isVar_MPAut h) = MeasureAlgebra.mk volume A hA :=
    (isVar_var h.1 (exists_isVar_MPAut h)).unique hvar_h_eq
  let c : LebesgueMeasureAlgebra :=
    MeasureAlgebra.mk volume (cyclicPartitionSet e δ 0) (cyclicPartitionSet_measurable hA e δ 0)
  have hc0 : c ≠ ⊥ := by
    intro hbot
    rw [MeasureAlgebra.mk_eq_bot_iff] at hbot
    have hembA : MeasurableEmbedding (Subtype.val : A → unitInterval) :=
      MeasurableEmbedding.subtype_coe hA
    have hembIco : MeasurableEmbedding (Subtype.val : Set.Ico 0 L → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ico
    have hvol_Ap0 :
        (volume : Measure unitInterval) (cyclicPartitionSet e δ 0) = ENNReal.ofReal δ := by
      dsimp [cyclicPartitionSet]
      rw [← hembA.comap_apply]
      have hmeas_J0 : MeasurableSet
          (Subtype.val ⁻¹' cyclicPartitionInterval δ 0 : Set (Set.Ico 0 L)) :=
        measurableSet_Ico.preimage measurable_subtype_coe
      rw [he.measure_preimage hmeas_J0.nullMeasurableSet, hembIco.comap_apply]
      have himg_J0 : Subtype.val '' (Subtype.val ⁻¹' cyclicPartitionInterval δ 0 :
          Set (Set.Ico 0 L)) = cyclicPartitionInterval δ 0 := by
        ext y
        constructor
        · rintro ⟨⟨y, _⟩, hyJ, rfl⟩; exact hyJ
        · intro hyJ
          have hy_ico : y ∈ Set.Ico 0 L := by
            refine ⟨?_, ?_⟩
            · simpa [cyclicPartitionInterval] using hyJ.1
            · have h1 : (1 : ℝ) * δ ≤ (m : ℝ) * δ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m)) hδ_pos.le
              have hy2 : y < 1 * δ := by simpa [cyclicPartitionInterval] using hyJ.2
              exact hy2.trans_le (h1.trans_eq hL_eq)
          exact ⟨⟨y, hy_ico⟩, hyJ, rfl⟩
      rw [himg_J0]
      dsimp [cyclicPartitionInterval]
      rw [Real.volume_Ico]
      simp
    rw [hvol_Ap0, ENNReal.ofReal_eq_zero] at hbot
    linarith [hδ_pos]
  have hca : c ≤ MeasureAlgebra.mk volume A hA := by
    rw [MeasureAlgebra.mk_le_mk_iff]
    rw [Set.sdiff_eq_empty.mpr (cyclicPartitionSet_subset e δ 0), measure_empty]
  have hpow_le : ∀ i : ℕ, i ≤ n →
      (h.1 ^ i) c ≤ MeasureAlgebra.mk volume (cyclicPartitionSet e δ i)
        (cyclicPartitionSet_measurable hA e δ i) := by
    intro i hi
    induction i with
    | zero => simp [c]
    | succ i ih =>
      have hi' : i ≤ n := Nat.le_of_succ_le hi
      have hih := ih hi'
      rw [pow_succ', RelIso.mul_apply]
      calc
        h.1 ((h.1 ^ i) c) ≤ h.1 (MeasureAlgebra.mk volume (cyclicPartitionSet e δ i)
            (cyclicPartitionSet_measurable hA e δ i)) := h.1.monotone hih
        _ ≤ MeasureAlgebra.mk volume (cyclicPartitionSet e δ (i + 1))
            (cyclicPartitionSet_measurable hA e δ (i + 1)) := by
          rw [hf_mk (cyclicPartitionSet e δ i) (cyclicPartitionSet_measurable hA e δ i),
            MeasureAlgebra.mk_le_mk_iff]
          have him_lt : i < m := by omega
          have hstep := hτ_step ⟨i, him_lt⟩
          have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hstep
          rw [Set.sdiff_eq_empty.mpr hstep, measure_empty]
  have hdisj : Pairwise (fun i j : Fin (n + 1) =>
      (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) := by
    intro i j hij
    have hi_le : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
    have hj_le : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
    have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun hval => hij (Fin.ext hval)
    rw [← le_bot_iff]
    calc
      (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c
          ≤ MeasureAlgebra.mk volume (cyclicPartitionSet e δ i.1)
              (cyclicPartitionSet_measurable hA e δ i.1) ⊓
            MeasureAlgebra.mk volume (cyclicPartitionSet e δ j.1)
              (cyclicPartitionSet_measurable hA e δ j.1) :=
        inf_le_inf (hpow_le i.1 hi_le) (hpow_le j.1 hj_le)
      _ = ⊥ := by
        rw [← MeasureAlgebra.mk_inter, MeasureAlgebra.mk_eq_bot_iff,
          (cyclicPartitionSet_disjoint e hδ_pos hij_nat).inter_eq, measure_empty]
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

/-- **Proposition 2.3(b)** (`prop:support-properties`) for `MPAut(ℳ)` (and hence `Aut(ℳ)`):
for every `⊥ ≠ a : ℳ` and `n ≥ 1`, there exist `h ∈ MPAut(ℳ)` and `⊥ ≠ c ≤ a` with `var(h) = a`
and `c, h(c), ..., h^n(c)` pairwise disjoint (hence `h^n ≠ 1`). -/
theorem prop23b_MPAut {a : LebesgueMeasureAlgebra} (ha0 : a ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) :
    ∃ h : MPAutMeasureAlgebra, ∃ c : LebesgueMeasureAlgebra, c ≠ ⊥ ∧ c ≤ a ∧
      var h.1 (exists_isVar_MPAut h) = a ∧
      Pairwise (fun i j : Fin (n + 1) => (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) ∧
      h ^ n ≠ 1 := by
  induction a using MeasureAlgebra.ind with
  | _ A hA =>
    have hpos : 0 < (volume : Measure unitInterval) A :=
      MeasureAlgebra.measure_pos_iff.mpr ha0
    have hfin : (volume : Measure unitInterval) A < ∞ := measure_lt_top _ _
    let L : ℝ := ((volume : Measure unitInterval) A).toReal
    have hL_pos : 0 < L := ENNReal.toReal_pos hpos.ne' hfin.ne
    have heq_vol : (volume : Measure unitInterval) A = (volume : Measure ℝ) (Set.Ico 0 L) := by
      rw [Real.volume_Ico, sub_zero]
      exact (ENNReal.ofReal_toReal hfin.ne).symm
    obtain ⟨e, he, hesymm⟩ :=
      exists_measurableEquiv_measurePreserving_restrict (volume : Measure unitInterval)
        (volume : Measure ℝ) hA measurableSet_Ico hpos hfin heq_vol
    let m : ℕ := n + 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let δ : ℝ := L / (m : ℝ)
    have hδ_pos : 0 < δ := div_pos hL_pos hm_pos
    let M₁ : ℝ := ((m - 1 : ℕ) : ℝ) * δ
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hM₁_pos : 0 < M₁ := mul_pos hm1_pos hδ_pos
    have hL_eq : (m : ℝ) * δ = L := mul_div_cancel₀ L hm_pos.ne'
    have hsum : M₁ + δ = L := by
      dsimp [M₁]
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      calc
        ((m - 1 : ℕ) : ℝ) * δ + δ = (((m - 1 : ℕ) : ℝ) + 1) * δ := by ring
        _ = (m : ℝ) * δ := by rw [hm_cast]
        _ = L := hL_eq
    exact prop23b_MPAut_of_equiv hn hA hδ_pos hM₁_pos rfl hL_eq hsum rfl e he hesymm

/-- **Proposition 2.3(b)** (`prop:support-properties`) for `Aut(ℳ)`. -/
theorem prop23b_Aut {a : LebesgueMeasureAlgebra} (ha0 : a ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) :
    ∃ h : AutMeasureAlgebra, ∃ c : LebesgueMeasureAlgebra, c ≠ ⊥ ∧ c ≤ a ∧
      var h (exists_isVar_Aut h) = a ∧
      Pairwise (fun i j : Fin (n + 1) => (h ^ (i : ℕ)) c ⊓ (h ^ (j : ℕ)) c = ⊥) ∧
      h ^ n ≠ 1 := by
  obtain ⟨h, c, hc0, hca, hvar, hdisj, hne⟩ := prop23b_MPAut ha0 n hn
  refine ⟨h.1, c, hc0, hca, hvar, hdisj, fun heq => hne (Subtype.ext ?_)⟩
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact heq

/-! ### 4. Local Movement, Theorem 3.3, and Corollary 3.4 for `MPAut(ℳ)` and `Aut(ℳ)` -/

theorem isLocallyMoving_MPAut : IsLocallyMoving MPAutMeasureAlgebra exists_isVar_MPAut := by
  intro a ha0
  obtain ⟨h, _, _, _, hvar, _, hne⟩ := prop23b_MPAut ha0 1 le_rfl
  refine ⟨h, by rw [pow_one] at hne; exact hne, hvar.le⟩

theorem isLocallyMoving_Aut : IsLocallyMoving (⊤ : Subgroup AutMeasureAlgebra)
    (fun g => exists_isVar_Aut g.1) := by
  intro a ha0
  obtain ⟨h, _, _, _, hvar, _, hne⟩ := prop23b_Aut ha0 1 le_rfl
  refine ⟨⟨h, trivial⟩, fun heq => hne ?_, hvar.le⟩
  rw [pow_one]
  exact congrArg Subtype.val heq

theorem isLocallyMovingComplete_MPAut :
    @IsLocallyMovingComplete LebesgueMeasureAlgebra
      MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure MPAutMeasureAlgebra := by
  let _ : CompleteBooleanAlgebra LebesgueMeasureAlgebra :=
    MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure
  intro a ha0
  obtain ⟨h, hh1, hha⟩ := isLocallyMoving_MPAut a ha0
  refine ⟨h, hh1, ?_⟩
  have heq : var h.1 (exists_isVar_of_complete h.1) = var h.1 (exists_isVar_MPAut h) :=
    (isVar_var h.1 (exists_isVar_of_complete h.1)).unique (isVar_var h.1 (exists_isVar_MPAut h))
  rw [heq]
  exact hha

theorem isLocallyMovingComplete_Aut :
    @IsLocallyMovingComplete LebesgueMeasureAlgebra
      MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure (⊤ : Subgroup AutMeasureAlgebra) := by
  let _ : CompleteBooleanAlgebra LebesgueMeasureAlgebra :=
    MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure
  intro a ha0
  obtain ⟨h, hh1, hha⟩ := isLocallyMoving_Aut a ha0
  refine ⟨h, hh1, ?_⟩
  have heq : var h.1 (exists_isVar_of_complete h.1) = var h.1 (exists_isVar_Aut h.1) :=
    (isVar_var h.1 (exists_isVar_of_complete h.1)).unique (isVar_var h.1 (exists_isVar_Aut h.1))
  rw [heq]
  exact hha

/-- **Theorem 3.3** (`thm:support-order`) for `MPAut(ℳ)`. -/
theorem phiLe_iff_var_le_MPAut (f g : MPAutMeasureAlgebra) :
    phiLe f g ↔ var f.1 (exists_isVar_MPAut f) ≤ var g.1 (exists_isVar_MPAut g) :=
  phiLe_iff_var_le isLocallyMoving_MPAut f g

/-- **Theorem 3.3** (`thm:support-order`) for `Aut(ℳ)`. -/
theorem phiLe_iff_var_le_Aut (f g : AutMeasureAlgebra) :
    phiLe f g ↔ var f (exists_isVar_Aut f) ≤ var g (exists_isVar_Aut g) := by
  let e : AutMeasureAlgebra ≃* (⊤ : Subgroup AutMeasureAlgebra) := Subgroup.topEquiv.symm
  rw [← phiLe_map_iff e, phiLe_iff_var_le isLocallyMoving_Aut]
  rfl

/-- **Corollary 3.4** (`cor:support-equality`) for `MPAut(ℳ)`. -/
theorem phiEq_iff_var_eq_MPAut (f g : MPAutMeasureAlgebra) :
    phiEq f g ↔ var f.1 (exists_isVar_MPAut f) = var g.1 (exists_isVar_MPAut g) :=
  phiEq_iff_var_eq isLocallyMoving_MPAut f g

/-- **Corollary 3.4** (`cor:support-equality`) for `Aut(ℳ)`. -/
theorem phiEq_iff_var_eq_Aut (f g : AutMeasureAlgebra) :
    phiEq f g ↔ var f (exists_isVar_Aut f) = var g (exists_isVar_Aut g) := by
  rw [phiEq_iff, phiLe_iff_var_le_Aut, phiLe_iff_var_le_Aut, le_antisymm_iff]

/-! ### 5. Countable Chain Condition Implies No Strictly Increasing `ω₁`-Chain -/

private lemma ord_succ_lt_aleph_one_ord {α : Ordinal.{0}}
    (hα : α < (Cardinal.aleph.{0} 1).ord) : Order.succ α < (Cardinal.aleph.{0} 1).ord := by
  rw [Cardinal.lt_ord] at hα ⊢
  have hle : α.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp hα
  have hsucc_card : (Order.succ α).card = α.card + 1 := by
    rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
  have hle0 : (Order.succ α).card ≤ ℵ₀ := by
    calc
      (Order.succ α).card = α.card + 1 := hsucc_card
      _ ≤ ℵ₀ + 1 := by gcongr
      _ = ℵ₀ := Cardinal.add_one_of_aleph0_le le_rfl
  exact hle0.trans_lt Cardinal.aleph0_lt_aleph_one

/-- Any measure algebra satisfying `HasCountableChainCondition` admits no strictly increasing
chain of length `ω₁`. -/
theorem no_omega1_chain_of_ccc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MeasureAlgebra.HasCountableChainCondition μ] :
    ¬ ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → MeasureAlgebra μ, StrictMono f := by
  rintro ⟨f, hf⟩
  let succIio : Set.Iio (Cardinal.aleph.{0} 1).ord → Set.Iio (Cardinal.aleph.{0} 1).ord :=
    fun α => ⟨Order.succ α.1, ord_succ_lt_aleph_one_ord α.2⟩
  let d : Set.Iio (Cardinal.aleph.{0} 1).ord → MeasureAlgebra μ :=
    fun α => f (succIio α) \ f α
  have hd_ne : ∀ α, d α ≠ ⊥ := by
    intro α hbot
    have hle : f (succIio α) ≤ f α := sdiff_eq_bot_iff.mp hbot
    have hlt : f α < f (succIio α) := hf (Order.lt_succ α.1)
    exact (lt_irrefl _ (hlt.trans_le hle))
  have hd_disj : Pairwise fun α β => Disjoint (d α) (d β) := by
    have hlt : ∀ α β : Set.Iio (Cardinal.aleph.{0} 1).ord, α < β → Disjoint (d α) (d β) := by
      intro α β hαβ
      have hsucc_le : succIio α ≤ β :=
        Subtype.coe_le_coe.mp (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr hαβ))
      have hfa_le_fb : d α ≤ f β := sdiff_le.trans (hf.monotone hsucc_le)
      exact Disjoint.mono_left hfa_le_fb disjoint_sdiff_self_right
    intro α β hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt α β h
    · exact (hlt β α h).symm
  have hd_inj : Function.Injective d := by
    intro α β heq
    by_contra hne
    have h0 := (hd_disj hne).eq_bot
    rw [heq, inf_idem] at h0
    exact hd_ne β h0
  have hcount_range : (Set.range d).Countable := by
    refine MeasureAlgebra.HasCountableChainCondition.countable_of_pairwise_disjoint ?_ ?_
    · rintro _ ⟨α, rfl⟩
      exact hd_ne α
    · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
      exact hd_disj fun h => hne (congrArg d h)
  have hcount_Iio : Countable (Set.Iio (Cardinal.aleph.{0} 1).ord) := by
    have hcount_sub : Countable (Set.range d) := hcount_range.to_subtype
    exact Function.Injective.countable (f := fun α => (⟨d α, Set.mem_range_self α⟩ : Set.range d))
      fun α β h => hd_inj (congrArg Subtype.val h)
  have hcard_le : #(Set.Iio (Cardinal.aleph.{0} 1).ord) ≤ Cardinal.lift.{1, 0} ℵ₀ := by
    simpa [Cardinal.lift_id, Cardinal.mk_nat] using
      Cardinal.lift_mk_le'.mpr
        ⟨⟨_, (Countable.exists_injective_nat (Set.Iio (Cardinal.aleph.{0} 1).ord)).choose_spec⟩⟩
  have hcard_eq : #(Set.Iio (Cardinal.aleph.{0} 1).ord) =
      Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  rw [hcard_eq] at hcard_le
  exact (Cardinal.lift_lt.mpr Cardinal.aleph0_lt_aleph_one).not_ge hcard_le

/-- `LebesgueMeasureAlgebra` admits no strictly increasing `ω₁`-chain. -/
theorem no_omega1_chain_lebesgue :
    ¬ ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → LebesgueMeasureAlgebra, StrictMono f :=
  no_omega1_chain_of_ccc (volume : Measure unitInterval)

end Papers.arxiv_math_0312472

