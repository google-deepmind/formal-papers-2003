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

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Locally Moving Support-Order Reconstruction and Rubin's Theorem

This module proves Lemma A.2, Lemma 3.2, Theorem 3.3, and Corollary 3.4 uniformly for any
Boolean algebra `B` and subgroup `G ≤ (B ≃o B)` whose elements admit variation suprema and which
is locally moving (`IsLocallyMoving`). It also derives Rubin's reconstruction theorem
(`rubin_reconstruction`) for complete Boolean algebras with locally moving automorphism subgroups.
-/

public section

namespace Papers.arxiv_math_0312472

section LocallyMovingTheory

variable {B : Type*} [BooleanAlgebra B]

/-- A subgroup `G ≤ Aut(B)` whose elements have variations is locally moving if every nonzero
element `a` bounds the variation of some nonidentity element of `G`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyMoving (G : Subgroup (B ≃o B)) (hvar : ∀ g : G, ∃ v, IsVar g.1 v) : Prop :=
  ∀ a : B, a ≠ ⊥ → ∃ g : G, g ≠ 1 ∧ var g.1 (hvar g) ≤ a

/-- Locally moving subgroup of a complete Boolean algebra (Section 4 of `arXiv:math/0312472v2`). -/
@[expose, nolint defsWithUnderscore]
def IsLocallyMovingComplete {B₀ : Type*} [CompleteBooleanAlgebra B₀]
    (G : Subgroup (B₀ ≃o B₀)) : Prop :=
  IsLocallyMoving G (fun g => exists_isVar_of_complete g.1)

theorem isLocallyMovingComplete_iff {B₀ : Type*} [CompleteBooleanAlgebra B₀]
    (G : Subgroup (B₀ ≃o B₀)) :
    IsLocallyMovingComplete G ↔
      ∀ a : B₀, a ≠ ⊥ →
        ∃ g : G, g ≠ 1 ∧ var g.1 (exists_isVar_of_complete g.1) ≤ a :=
  Iff.rfl

private lemma isVar_mul_eq_sup_of_disjoint {u v : B ≃o B} {vu vv w : B}
    (hu : IsVar u vu) (hv : IsVar v vv) (hw : IsVar (u * v) w) (hdisj : vu ⊓ vv = ⊥) :
    w = vu ⊔ vv := by
  apply le_antisymm (hu.mul_le hv hw)
  refine sup_le ?_ ?_
  · apply hu.var_le
    intro x hx
    have hxv : x ≤ vu := hu.le_var hx
    have hxdisj : x ⊓ vv = ⊥ := le_bot_iff.mp (hdisj ▸ inf_le_inf_right vv hxv)
    apply hw.le_var
    change u (v x) ⊓ x = ⊥
    rwa [hv.fixes_of_disjoint hxdisj]
  · apply hv.var_le
    intro y hy
    have hyv : y ≤ vv := hv.le_var hy
    have hy_img : v y ≤ vv := by
      calc
        v y ≤ v vv := v.monotone hyv
        _ = vv := hv.apply_var
    have hydisj : v y ⊓ vu = ⊥ := by
      rw [inf_comm, ← le_bot_iff]
      calc
        vu ⊓ v y ≤ vu ⊓ vv := inf_le_inf_left vu hy_img
        _ = ⊥ := hdisj
    apply hw.le_var
    change u (v y) ⊓ y = ⊥
    rwa [hu.fixes_of_disjoint hydisj]

private lemma isVar_apply_eq_of_commute {f g : B ≃o B} {vf : B} (hf : IsVar f vf)
    (hcomm : f * g = g * f) : g vf = vf := by
  have h1 : conj f g = f := by
    dsimp [conj]
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hf' : IsVar (conj f g) (g vf) := hf.conj
  rw [h1] at hf'
  exact hf'.unique hf

private lemma exists_disjoint_of_ne_id_on_le {f : B ≃o B} {e x : B}
    (hxe : x ≤ e) (hx : f x ≠ x) : ∃ c : B, c ≠ ⊥ ∧ c ≤ e ∧ c ⊓ f c = ⊥ := by
  by_cases h1 : x ≤ f x
  · have h2 : ¬ (f x ≤ x) := fun hle => hx (le_antisymm hle h1)
    have hne : f x \ x ≠ ⊥ := sdiff_eq_bot_iff.not.mpr h2
    let c := f⁻¹ (f x \ x)
    have hc0 : c ≠ ⊥ := fun hbot => hne (by
      have := congrArg f hbot
      simpa [c] using this)
    have hcx : c ≤ x := by
      have : f c ≤ f x := by simp [c, sdiff_le]
      exact (f.map_rel_iff).mp this
    refine ⟨c, hc0, hcx.trans hxe, ?_⟩
    have hfc : f c = f x \ x := by simp [c]
    rw [hfc, ← le_bot_iff]
    calc
      c ⊓ (f x \ x) ≤ x ⊓ (f x \ x) := inf_le_inf_right _ hcx
      _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_right
  · have hne : x \ f x ≠ ⊥ := sdiff_eq_bot_iff.not.mpr h1
    refine ⟨x \ f x, hne, sdiff_le.trans hxe, ?_⟩
    rw [← le_bot_iff]
    calc
      (x \ f x) ⊓ f (x \ f x) ≤ (x \ f x) ⊓ f x :=
        inf_le_inf_left _ (f.monotone sdiff_le)
      _ = ⊥ := disjoint_iff.mp disjoint_sdiff_self_left

/-- For any locally moving subgroup `G ≤ Aut(B)`, every nonzero `a : B` and `n ≥ 1` admit
`h ∈ Sp_G(a)` and `⊥ ≠ c ≤ a` with `c, h(c), ..., h^n(c)` pairwise disjoint. -/
theorem exists_disjoint_iterates_of_locallyMoving {G : Subgroup (B ≃o B)}
    {hvar : ∀ g : G, ∃ v, IsVar g.1 v} (hlm : IsLocallyMoving G hvar) :
    ∀ (n : ℕ), 1 ≤ n → ∀ {a : B}, a ≠ ⊥ →
      ∃ h : G, ∃ c : B, c ≠ ⊥ ∧ c ≤ a ∧ var h.1 (hvar h) ≤ a ∧
        Pairwise (fun i j : Fin (n + 1) => (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro a ha0
    obtain ⟨h, hh1, hha⟩ := hlm a ha0
    have hv0 : var h.1 (hvar h) ≠ ⊥ :=
      (isVar_var h.1 (hvar h)).ne_one_iff.mp (fun heq => hh1 (Subtype.ext heq))
    obtain ⟨c, hc0, hcv, hcd⟩ := (isVar_var h.1 (hvar h)).exists_disjoint_of_le hv0 le_rfl
    refine ⟨h, c, hc0, hcv.trans hha, hha, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hcd
    · simpa [inf_comm] using hcd
    · exact absurd rfl hij
  | succ n hn ih =>
    intro a ha0
    obtain ⟨h, e, he0, hea, hha, hdisj⟩ := ih ha0
    by_cases hfix : ∀ x ≤ e, (h.1 ^ (n + 1)) x = x
    · have hne_e : (h.1 ^ n) e ≠ ⊥ := fun hbot => he0 (by
        apply (h.1 ^ n).injective
        rwa [(h.1 ^ n).map_bot])
      have hle_a : (h.1 ^ n) e ≤ a := by
        have ha_fix : h.1 a = a := (isVar_var h.1 (hvar h)).apply_eq_self_of_le hha
        have hpow_fix : (h.1 ^ n) a = a := by
          clear hfix hdisj hea hha he0 hne_e hn ih
          induction n with
          | zero => simp
          | succ k ihk => rw [pow_succ', RelIso.mul_apply, ihk, ha_fix]
        calc
          (h.1 ^ n) e ≤ (h.1 ^ n) a := (h.1 ^ n).monotone hea
          _ = a := hpow_fix
      obtain ⟨g, hg1, hga⟩ := hlm ((h.1 ^ n) e) hne_e
      have hvg0 : var g.1 (hvar g) ≠ ⊥ :=
        (isVar_var g.1 (hvar g)).ne_one_iff.mp (fun heq => hg1 (Subtype.ext heq))
      obtain ⟨c₀, hc₀0, hc₀vg, hc₀d⟩ :=
        (isVar_var g.1 (hvar g)).exists_disjoint_of_le hvg0 le_rfl
      have hc₀e : c₀ ≤ (h.1 ^ n) e := hc₀vg.trans hga
      let c := (h.1⁻¹ ^ n) c₀
      have hc0 : c ≠ ⊥ := fun hbot => hc₀0 (by
        have := congrArg (h.1 ^ n) hbot
        have hinv : (h.1 ^ n) c = c₀ := by
          dsimp [c]
          rw [inv_pow, ← RelIso.mul_apply, mul_inv_cancel, RelIso.one_apply]
        rwa [hinv, (h.1 ^ n).map_bot] at this)
      have hce : c ≤ e := by
        have := (h.1⁻¹ ^ n).monotone hc₀e
        have hinv : (h.1⁻¹ ^ n) ((h.1 ^ n) e) = e := by
          rw [inv_pow, ← RelIso.mul_apply, inv_mul_cancel, RelIso.one_apply]
        rwa [hinv] at this
      have hpow_c : (h.1 ^ n) c = c₀ := by
        dsimp [c]
        rw [inv_pow, ← RelIso.mul_apply, mul_inv_cancel, RelIso.one_apply]
      let u : G := g * h
      have hua : var u.1 (hvar u) ≤ a :=
        ((isVar_var g.1 (hvar g)).mul_le (isVar_var h.1 (hvar h))
          (isVar_var u.1 (hvar u))).trans (sup_le (hga.trans hle_a) hha)
      have hu_lt_n : ∀ k : ℕ, k < n → (u.1 ^ k) c = (h.1 ^ k) c := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hkn : k < n := Nat.lt_of_succ_lt hk
          have hpow_le : (h.1 ^ (k + 1)) c ≤ (h.1 ^ (k + 1)) e :=
            (h.1 ^ (k + 1)).monotone hce
          have hdisj_kn : (h.1 ^ (k + 1)) e ⊓ (h.1 ^ n) e = ⊥ := by
            let i₁ : Fin (n + 1) := ⟨k + 1, Nat.lt_succ_of_lt hk⟩
            let i₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
            have hne : i₁ ≠ i₂ := fun heq => Nat.ne_of_lt hk (congrArg Fin.val heq)
            exact hdisj hne
          have hdisj_vg : (h.1 ^ (k + 1)) c ⊓ var g.1 (hvar g) = ⊥ := by
            rw [← le_bot_iff]
            calc
              (h.1 ^ (k + 1)) c ⊓ var g.1 (hvar g) ≤ (h.1 ^ (k + 1)) e ⊓ (h.1 ^ n) e :=
                inf_le_inf hpow_le hga
              _ = ⊥ := hdisj_kn
          rw [pow_succ', RelIso.mul_apply, ihk hkn]
          change g.1 (h.1 ((h.1 ^ k) c)) = (h.1 ^ (k + 1)) c
          have hh' : h.1 ((h.1 ^ k) c) = (h.1 ^ (k + 1)) c := by
            rw [← RelIso.mul_apply, ← pow_succ']
          rw [hh']
          exact (isVar_var g.1 (hvar g)).fixes_of_disjoint hdisj_vg
      have hu_n : (u.1 ^ n) c = g.1 c₀ := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
        have hm_lt : m < n := by omega
        have hstep := hu_lt_n m hm_lt
        have hn_eq : n = m + 1 := hm
        rw [hn_eq, pow_succ', RelIso.mul_apply, hstep]
        change g.1 (h.1 ((h.1 ^ m) c)) = g.1 c₀
        have hh' : h.1 ((h.1 ^ m) c) = (h.1 ^ n) c := by
          rw [hn_eq, ← RelIso.mul_apply, ← pow_succ']
        rw [hh', hpow_c]
      have hu_succ_n : (u.1 ^ (n + 1)) c = (h.1⁻¹ ^ n) (g.1 c₀) := by
        rw [pow_succ', RelIso.mul_apply, hu_n]
        change g.1 (h.1 (g.1 c₀)) = (h.1⁻¹ ^ n) (g.1 c₀)
        have hgc₀_le : g.1 c₀ ≤ (h.1 ^ n) e := by
          calc
            g.1 c₀ ≤ g.1 ((h.1 ^ n) e) := g.1.monotone hc₀e
            _ = (h.1 ^ n) e := (isVar_var g.1 (hvar g)).apply_eq_self_of_le hga
        let x := (h.1⁻¹ ^ n) (g.1 c₀)
        have hxe : x ≤ e := by
          have := (h.1⁻¹ ^ n).monotone hgc₀_le
          have hinv : (h.1⁻¹ ^ n) ((h.1 ^ n) e) = e := by
            rw [inv_pow, ← RelIso.mul_apply, inv_mul_cancel, RelIso.one_apply]
          rwa [hinv] at this
        have hx_inv : (h.1 ^ n) x = g.1 c₀ := by
          dsimp [x]
          rw [inv_pow, ← RelIso.mul_apply, mul_inv_cancel, RelIso.one_apply]
        have hhgc₀ : h.1 (g.1 c₀) = x := by
          rw [← hx_inv, ← RelIso.mul_apply, ← pow_succ']
          exact hfix x hxe
        rw [hhgc₀]
        have hdisj_0n : e ⊓ (h.1 ^ n) e = ⊥ := by
          let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
          let iₙ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          have hne : i₀ ≠ iₙ := fun heq =>
            Nat.ne_of_lt hn (congrArg Fin.val heq)
          exact hdisj hne
        have hdisj_x : x ⊓ var g.1 (hvar g) = ⊥ := by
          rw [← le_bot_iff]
          calc
            x ⊓ var g.1 (hvar g) ≤ e ⊓ (h.1 ^ n) e := inf_le_inf hxe hga
            _ = ⊥ := hdisj_0n
        exact (isVar_var g.1 (hvar g)).fixes_of_disjoint hdisj_x
      have hu_succ_n_le : (u.1 ^ (n + 1)) c ≤ e := by
        rw [hu_succ_n]
        have hgc₀_le : g.1 c₀ ≤ (h.1 ^ n) e := by
          calc
            g.1 c₀ ≤ g.1 ((h.1 ^ n) e) := g.1.monotone hc₀e
            _ = (h.1 ^ n) e := (isVar_var g.1 (hvar g)).apply_eq_self_of_le hga
        have := (h.1⁻¹ ^ n).monotone hgc₀_le
        have hinv : (h.1⁻¹ ^ n) ((h.1 ^ n) e) = e := by
          rw [inv_pow, ← RelIso.mul_apply, inv_mul_cancel, RelIso.one_apply]
        rwa [hinv] at this
      have hu_disj : Pairwise (fun i j : Fin (n + 2) =>
          (u.1 ^ (i : ℕ)) c ⊓ (u.1 ^ (j : ℕ)) c = ⊥) := by
        have hlt : ∀ i j : Fin (n + 2), i < j →
            (u.1 ^ (i : ℕ)) c ⊓ (u.1 ^ (j : ℕ)) c = ⊥ := by
          intro i j hij
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj_lt | hj_eq
          · -- j < n + 1
            have hi_lt : (i : ℕ) < n := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj_lt)
            rw [hu_lt_n i.1 hi_lt]
            have hci : (h.1 ^ i.1) c ≤ (h.1 ^ i.1) e := (h.1 ^ i.1).monotone hce
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_lt_n | hj_eq_n
            · rw [hu_lt_n j.1 hj_lt_n, ← le_bot_iff]
              have hcj : (h.1 ^ j.1) c ≤ (h.1 ^ j.1) e := (h.1 ^ j.1).monotone hce
              let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt hi_lt⟩
              let j' : Fin (n + 1) := ⟨j.1, Nat.lt_succ_of_lt hj_lt_n⟩
              have hne' : i' ≠ j' := fun heq =>
                (Fin.lt_def.mp hij).ne (congrArg (Fin.val : Fin (n + 1) → ℕ) heq)
              calc
                (h.1 ^ i.1) c ⊓ (h.1 ^ j.1) c ≤ (h.1 ^ i.1) e ⊓ (h.1 ^ j.1) e :=
                  inf_le_inf hci hcj
                _ = ⊥ := hdisj hne'
            · rw [hj_eq_n, hu_n, ← le_bot_iff]
              have hgc₀_le : g.1 c₀ ≤ (h.1 ^ n) e := by
                calc
                  g.1 c₀ ≤ g.1 ((h.1 ^ n) e) := g.1.monotone hc₀e
                  _ = (h.1 ^ n) e := (isVar_var g.1 (hvar g)).apply_eq_self_of_le hga
              let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt hi_lt⟩
              let j' : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
              have hne' : i' ≠ j' := fun heq => Nat.ne_of_lt hi_lt (congrArg Fin.val heq)
              calc
                (h.1 ^ i.1) c ⊓ g.1 c₀ ≤ (h.1 ^ i.1) e ⊓ (h.1 ^ n) e :=
                  inf_le_inf hci hgc₀_le
                _ = ⊥ := hdisj hne'
          · -- j = n + 1
            rw [hj_eq, hu_succ_n]
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · rw [hi0, pow_zero, RelIso.one_apply]
              apply (h.1 ^ n).injective
              rw [map_inf, (h.1 ^ n).map_bot, hpow_c]
              have hinv : (h.1 ^ n) ((h.1⁻¹ ^ n) (g.1 c₀)) = g.1 c₀ := by
                rw [inv_pow, ← RelIso.mul_apply, mul_inv_cancel, RelIso.one_apply]
              rw [hinv]
              exact hc₀d
            · rw [← hu_succ_n, ← le_bot_iff]
              have hij_val : (i : ℕ) < n + 1 := hj_eq ▸ Fin.lt_def.mp hij
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij_val) with hi_lt | hi_eq
              · rw [hu_lt_n i.1 hi_lt]
                have hci : (h.1 ^ i.1) c ≤ (h.1 ^ i.1) e := (h.1 ^ i.1).monotone hce
                let i' : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt hi_lt⟩
                let j' : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
                have hne' : i' ≠ j' := fun heq => Nat.ne_of_gt hipos (congrArg Fin.val heq)
                calc
                  (h.1 ^ i.1) c ⊓ (u.1 ^ (n + 1)) c ≤ (h.1 ^ i.1) e ⊓ e :=
                    inf_le_inf hci hu_succ_n_le
                  _ = ⊥ := hdisj hne'
              · rw [hi_eq, hu_n]
                have hgc₀_le : g.1 c₀ ≤ (h.1 ^ n) e := by
                  calc
                    g.1 c₀ ≤ g.1 ((h.1 ^ n) e) := g.1.monotone hc₀e
                    _ = (h.1 ^ n) e := (isVar_var g.1 (hvar g)).apply_eq_self_of_le hga
                let i' : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
                let j' : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
                have hne' : i' ≠ j' := fun heq => Nat.ne_of_gt hn (congrArg Fin.val heq)
                calc
                  g.1 c₀ ⊓ (u.1 ^ (n + 1)) c ≤ (h.1 ^ n) e ⊓ e :=
                    inf_le_inf hgc₀_le hu_succ_n_le
                  _ = ⊥ := hdisj hne'
        intro i j hij
        rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
        · exact hlt i j hlt_ij
        · rw [inf_comm]; exact hlt j i hgt_ij
      exact ⟨u, c, hc0, hce.trans hea, hua, hu_disj⟩
    · push Not at hfix
      obtain ⟨x, hxe, hxne⟩ := hfix
      obtain ⟨c, hc0, hce, hcd⟩ := exists_disjoint_of_ne_id_on_le hxe hxne
      refine ⟨h, c, hc0, hce.trans hea, hha, ?_⟩
      have hlt : ∀ i j : Fin (n + 2), i < j →
          (h.1 ^ (i : ℕ)) c ⊓ (h.1 ^ (j : ℕ)) c = ⊥ := by
        intro i j hij
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj_lt | hj_eq
        · have hci : (h.1 ^ i.1) c ≤ (h.1 ^ i.1) e := (h.1 ^ i.1).monotone hce
          have hcj : (h.1 ^ j.1) c ≤ (h.1 ^ j.1) e := (h.1 ^ j.1).monotone hce
          let i' : Fin (n + 1) := ⟨i.1, Nat.lt_trans hij hj_lt⟩
          let j' : Fin (n + 1) := ⟨j.1, hj_lt⟩
          have hne' : i' ≠ j' := fun heq =>
            (Fin.lt_def.mp hij).ne (congrArg (Fin.val : Fin (n + 1) → ℕ) heq)
          rw [← le_bot_iff]
          calc
            (h.1 ^ i.1) c ⊓ (h.1 ^ j.1) c ≤ (h.1 ^ i.1) e ⊓ (h.1 ^ j.1) e :=
              inf_le_inf hci hcj
            _ = ⊥ := hdisj hne'
        · rw [hj_eq]
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · rw [hi0, pow_zero, RelIso.one_apply]
            exact hcd
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hipos)
            have hi_lt : i.1 < n + 1 := hj_eq ▸ hij
            have hm_lt : m < n := by omega
            have hcm : (h.1 ^ m) c ≤ (h.1 ^ m) e := (h.1 ^ m).monotone hce
            have hcn : (h.1 ^ n) c ≤ (h.1 ^ n) e := (h.1 ^ n).monotone hce
            let i' : Fin (n + 1) := ⟨m, Nat.lt_succ_of_lt hm_lt⟩
            let j' : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
            have hne' : i' ≠ j' := fun heq => Nat.ne_of_lt hm_lt (congrArg Fin.val heq)
            have hdisj_mn : (h.1 ^ m) c ⊓ (h.1 ^ n) c = ⊥ := by
              rw [← le_bot_iff]
              calc
                (h.1 ^ m) c ⊓ (h.1 ^ n) c ≤ (h.1 ^ m) e ⊓ (h.1 ^ n) e := inf_le_inf hcm hcn
                _ = ⊥ := hdisj hne'
            have heq1 : (h.1 ^ i.1) c = h.1 ((h.1 ^ m) c) := by
              rw [hm, pow_succ', RelIso.mul_apply]
            have heq2 : (h.1 ^ (n + 1)) c = h.1 ((h.1 ^ n) c) := by
              rw [pow_succ', RelIso.mul_apply]
            rw [heq1, heq2, ← map_inf, hdisj_mn, h.1.map_bot]
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
      · exact hlt i j hlt_ij
      · rw [inf_comm]; exact hlt j i hgt_ij

/-- **Lemma A.2(c)** (`lem:local-moving-tools`): If `0 ≠ a ≤ var(f) ⊓ var(g)`, there exists
`h ∈ Sp_G(a)` such that `f^h` does not commute with `g`. -/
theorem local_moving_tools_c {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) {f g : G} {a : B} (ha0 : a ≠ ⊥)
    (haf : a ≤ var f.1 (hvar f)) (hag : a ≤ var g.1 (hvar g)) :
    ∃ h ∈ Sp G hvar a,
      comm ⟨conj f.1 h.1, G.mul_mem (G.mul_mem h.2 f.2) (G.inv_mem h.2)⟩ g ≠ 1 := by
  by_cases hfg : f * g = g * f
  · let gs : Fin 2 → B ≃o B := ![f.1, g.1]
    let vgs : Fin 2 → B := ![var f.1 (hvar f), var g.1 (hvar g)]
    have hvgs : ∀ i, IsVar (gs i) (vgs i) := by
      intro i; fin_cases i
      · exact isVar_var f.1 (hvar f)
      · exact isVar_var g.1 (hvar g)
    have hale : ∀ i, a ≤ vgs i := by
      intro i; fin_cases i <;> assumption
    obtain ⟨b₁, hb₁0, hb₁a, hb₁d⟩ := IsVar.exists_disjoint_of_le_fin hvgs ha0 hale
    have hfb₁ : b₁ ⊓ f.1 b₁ = ⊥ := hb₁d 0
    have hgb₁ : b₁ ⊓ g.1 b₁ = ⊥ := hb₁d 1
    let fg : G := f * g
    by_cases hcase : b₁ ⊓ var fg.1 (hvar fg) = ⊥
    · have hfg_fix : ∀ x ≤ b₁, fg.1 x = x := fun x hx =>
        (isVar_var fg.1 (hvar fg)).fixes_of_disjoint
          (le_bot_iff.mp (hcase ▸ inf_le_inf_right _ hx))
      obtain ⟨h, c, hc0, hcb₁, hhb₁, hdisj⟩ :=
        exists_disjoint_iterates_of_locallyMoving hlm 2 (by omega) hb₁0
      refine ⟨h, hhb₁.trans hb₁a, ?_⟩
      intro hcomm
      rw [comm_eq_one_iff] at hcomm
      have hcomm' : conj f.1 h.1 * g.1 = g.1 * conj f.1 h.1 :=
        congrArg Subtype.val hcomm
      have hfc_disj : f.1 c ⊓ b₁ = ⊥ := by
        rw [← le_bot_iff]
        calc
          f.1 c ⊓ b₁ ≤ f.1 b₁ ⊓ b₁ := inf_le_inf_right _ (f.1.monotone hcb₁)
          _ = ⊥ := by rw [inf_comm]; exact hfb₁
      have hh_fc : h.1 (f.1 c) = f.1 c :=
        (isVar_var h.1 (hvar h)).fixes_of_disjoint
          (le_bot_iff.mp (hfc_disj ▸ inf_le_inf_left _ hhb₁))
      have hh_b₁ : h.1 b₁ = b₁ := (isVar_var h.1 (hvar h)).apply_eq_self_of_le hhb₁
      have hhc_b₁ : h.1 c ≤ b₁ := hh_b₁ ▸ h.1.monotone hcb₁
      have hghc_disj : g.1 (h.1 c) ⊓ b₁ = ⊥ := by
        rw [← le_bot_iff]
        calc
          g.1 (h.1 c) ⊓ b₁ ≤ g.1 b₁ ⊓ b₁ := inf_le_inf_right _ (g.1.monotone hhc_b₁)
          _ = ⊥ := by rw [inf_comm]; exact hgb₁
      have hhinv_ghc : h.1⁻¹ (g.1 (h.1 c)) = g.1 (h.1 c) :=
        ((isVar_var h.1 (hvar h)).inv).fixes_of_disjoint
          (le_bot_iff.mp (hghc_disj ▸ inf_le_inf_left _ hhb₁))
      have lhs_eq : (g.1 * conj f.1 h.1) (h.1 c) = c := by
        change g.1 (h.1 (f.1 (h.1⁻¹ (h.1 c)))) = c
        rw [RelIso.inv_apply_self, hh_fc]
        change (g * f).1 c = c
        rw [← hfg]
        exact hfg_fix c hcb₁
      have rhs_eq : (conj f.1 h.1 * g.1) (h.1 c) = (h.1 ^ 2) c := by
        change h.1 (f.1 (h.1⁻¹ (g.1 (h.1 c)))) = (h.1 ^ 2) c
        rw [hhinv_ghc]
        have hfg_hc : f.1 (g.1 (h.1 c)) = h.1 c := hfg_fix (h.1 c) hhc_b₁
        change h.1 (fg.1 (h.1 c)) = (h.1 ^ 2) c
        rw [hfg_fix (h.1 c) hhc_b₁, pow_two, RelIso.mul_apply]
      have hcontra : (h.1 ^ 2) c = c := by
        have := congrFun (congrArg DFunLike.coe hcomm') (h.1 c)
        exact rhs_eq.symm.trans (this.trans lhs_eq)
      have hdisj02 : (h.1 ^ 0) c ⊓ (h.1 ^ 2) c = ⊥ :=
        hdisj (show (0 : Fin 3) ≠ 2 by decide)
      rw [pow_zero, RelIso.one_apply, hcontra, inf_idem] at hdisj02
      exact hc0 hdisj02
    · obtain ⟨b, hb0, hbb₁_var, hbd⟩ :=
        (isVar_var fg.1 (hvar fg)).exists_disjoint_of_le hcase inf_le_right
      have hbb₁ : b ≤ b₁ := hbb₁_var.trans inf_le_left
      have hfgb : b ⊓ fg.1 b = ⊥ := hbd
      obtain ⟨h, c, hc0, hcb, hhb, hdisj⟩ :=
        exists_disjoint_iterates_of_locallyMoving hlm 2 (by omega) hb0
      refine ⟨h, hhb.trans (hbb₁.trans hb₁a), ?_⟩
      intro hcomm
      rw [comm_eq_one_iff] at hcomm
      have hcomm' : conj f.1 h.1 * g.1 = g.1 * conj f.1 h.1 :=
        congrArg Subtype.val hcomm
      have hcb₁ : c ≤ b₁ := hcb.trans hbb₁
      have hfc_disj : f.1 c ⊓ b = ⊥ := by
        rw [← le_bot_iff]
        calc
          f.1 c ⊓ b ≤ f.1 b₁ ⊓ b₁ := inf_le_inf (f.1.monotone hcb₁) hbb₁
          _ = ⊥ := by rw [inf_comm]; exact hfb₁
      have hh_fc : h.1 (f.1 c) = f.1 c :=
        (isVar_var h.1 (hvar h)).fixes_of_disjoint
          (le_bot_iff.mp (hfc_disj ▸ inf_le_inf_left _ hhb))
      have hh_b : h.1 b = b := (isVar_var h.1 (hvar h)).apply_eq_self_of_le hhb
      have hhc_b : h.1 c ≤ b := hh_b ▸ h.1.monotone hcb
      have hhc_b₁ : h.1 c ≤ b₁ := hhc_b.trans hbb₁
      have hghc_disj : g.1 (h.1 c) ⊓ b = ⊥ := by
        rw [← le_bot_iff]
        calc
          g.1 (h.1 c) ⊓ b ≤ g.1 b₁ ⊓ b₁ := inf_le_inf (g.1.monotone hhc_b₁) hbb₁
          _ = ⊥ := by rw [inf_comm]; exact hgb₁
      have hhinv_ghc : h.1⁻¹ (g.1 (h.1 c)) = g.1 (h.1 c) :=
        ((isVar_var h.1 (hvar h)).inv).fixes_of_disjoint
          (le_bot_iff.mp (hghc_disj ▸ inf_le_inf_left _ hhb))
      have hfghc_disj : fg.1 (h.1 c) ⊓ b = ⊥ := by
        rw [← le_bot_iff]
        calc
          fg.1 (h.1 c) ⊓ b ≤ fg.1 b ⊓ b := inf_le_inf_right _ (fg.1.monotone hhc_b)
          _ = ⊥ := by rw [inf_comm]; exact hfgb
      have hh_fghc : h.1 (fg.1 (h.1 c)) = fg.1 (h.1 c) :=
        (isVar_var h.1 (hvar h)).fixes_of_disjoint
          (le_bot_iff.mp (hfghc_disj ▸ inf_le_inf_left _ hhb))
      have lhs_eq : (g.1 * conj f.1 h.1) (h.1 c) = fg.1 c := by
        change g.1 (h.1 (f.1 (h.1⁻¹ (h.1 c)))) = fg.1 c
        rw [RelIso.inv_apply_self, hh_fc]
        change (g * f).1 c = (f * g).1 c
        rw [← hfg]
      have rhs_eq : (conj f.1 h.1 * g.1) (h.1 c) = fg.1 (h.1 c) := by
        change h.1 (f.1 (h.1⁻¹ (g.1 (h.1 c)))) = fg.1 (h.1 c)
        rw [hhinv_ghc]
        exact hh_fghc
      have heq : fg.1 (h.1 c) = fg.1 c := by
        have := congrFun (congrArg DFunLike.coe hcomm') (h.1 c)
        exact rhs_eq.symm.trans (this.trans lhs_eq)
      have hce : h.1 c = c := fg.1.injective heq
      have hdisj01 : (h.1 ^ 0) c ⊓ (h.1 ^ 1) c = ⊥ :=
        hdisj (show (0 : Fin 3) ≠ 1 by decide)
      rw [pow_zero, pow_one, RelIso.one_apply, hce, inf_idem] at hdisj01
      exact hc0 hdisj01
  · refine ⟨1, ?_, ?_⟩
    · change var (1 : B ≃o B) _ ≤ a
      have hv : var (1 : B ≃o B) (hvar 1) = ⊥ :=
        (isVar_var (1 : B ≃o B) (hvar 1)).unique (IsVar.var_eq_bot_of_eq_one rfl)
      rw [hv]
      exact bot_le
    · intro hcomm
      apply hfg
      rw [comm_eq_one_iff] at hcomm
      have hconj1 : (⟨conj f.1 (1 : G).1, G.mul_mem (G.mul_mem (1 : G).2 f.2)
          (G.inv_mem (1 : G).2)⟩ : G) = f := by
        ext x; simp [conj]
      rwa [hconj1] at hcomm

/-- **Lemma A.2(d)** (`lem:local-moving-tools`): If `g ∈ G` and `0 ≠ a ≤ var(g)`, there exists
`k ∈ Sp_G(a)` that does not commute with `g`. -/
theorem local_moving_tools_d {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) {g : G} {a : B} (ha0 : a ≠ ⊥)
    (hag : a ≤ var g.1 (hvar g)) :
    ∃ k ∈ Sp G hvar a, comm k g ≠ 1 := by
  obtain ⟨f, hf1, hfa⟩ := hlm a ha0
  have hvf0 : var f.1 (hvar f) ≠ ⊥ :=
    (isVar_var f.1 (hvar f)).ne_one_iff.mp (fun heq => hf1 (Subtype.ext heq))
  obtain ⟨h, hha', hcomm⟩ :=
    local_moving_tools_c hlm hvf0 le_rfl (hfa.trans hag)
  let k : G := ⟨conj f.1 h.1, G.mul_mem (G.mul_mem h.2 f.2) (G.inv_mem h.2)⟩
  refine ⟨k, ?_, hcomm⟩
  change var k.1 (hvar k) ≤ a
  have hvk : var k.1 (hvar k) = h.1 (var f.1 (hvar f)) :=
    (isVar_var k.1 (hvar k)).unique (isVar_var f.1 (hvar f)).conj
  rw [hvk]
  have hh_fix : h.1 a = a := (isVar_var h.1 (hvar h)).apply_eq_self_of_le (hha'.trans hfa)
  calc
    h.1 (var f.1 (hvar f)) ≤ h.1 a := h.1.monotone hfa
    _ = a := hh_fix

/-- **Lemma 3.2(a)** (`lem:phi1-characterization`): If `var(f) ⊓ var(f') = ⊥`, then `φ₁(f, f')`. -/
theorem phi1_of_disjoint_var {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) {f f' : G}
    (hdisj : var f.1 (hvar f) ⊓ var f'.1 (hvar f') = ⊥) : phi1 f f' := by
  intro g hgf
  have hgf_disj : var g.1 (hvar g) ⊓ var f.1 (hvar f) ≠ ⊥ := by
    intro h0
    apply hgf
    rw [comm_eq_one_iff]
    exact Subtype.ext ((isVar_var g.1 (hvar g)).commute_of_disjoint (isVar_var f.1 (hvar f)) h0)
  let gs : Fin 2 → B ≃o B := ![g.1, f.1]
  let vgs : Fin 2 → B := ![var g.1 (hvar g), var f.1 (hvar f)]
  have hvgs : ∀ i, IsVar (gs i) (vgs i) := by
    intro i; fin_cases i
    · exact isVar_var g.1 (hvar g)
    · exact isVar_var f.1 (hvar f)
  obtain ⟨a, ha0, ha_inf, had⟩ :=
    IsVar.exists_disjoint_of_le_fin hvgs hgf_disj (fun i => by
      fin_cases i
      · exact inf_le_left
      · exact inf_le_right)
  have hag : a ≤ var g.1 (hvar g) := ha_inf.trans inf_le_left
  have haf : a ≤ var f.1 (hvar f) := ha_inf.trans inf_le_right
  have had_g : a ⊓ g.1 a = ⊥ := had 0
  obtain ⟨f₁, hf₁1, hf₁a⟩ := hlm a ha0
  let a₁ := var f₁.1 (hvar f₁)
  have ha₁0 : a₁ ≠ ⊥ :=
    (isVar_var f₁.1 (hvar f₁)).ne_one_iff.mp (fun heq => hf₁1 (Subtype.ext heq))
  have ha₁f : a₁ ≤ var f.1 (hvar f) := hf₁a.trans haf
  have ha₁g_disj : a₁ ⊓ g.1 a₁ = ⊥ := by
    rw [← le_bot_iff]
    calc
      a₁ ⊓ g.1 a₁ ≤ a ⊓ g.1 a := inf_le_inf hf₁a (g.1.monotone hf₁a)
      _ = ⊥ := had_g
  let g₁ : G := ⟨comm g.1 f₁.1, G.mul_mem (G.mul_mem (G.mul_mem g.2 f₁.2) (G.inv_mem g.2))
    (G.inv_mem f₁.2)⟩
  have hg₁_eq : g₁.1 = conj f₁.1 g.1 * f₁.1⁻¹ := by
    change comm g.1 f₁.1 = conj f₁.1 g.1 * f₁.1⁻¹
    rw [comm_def, conj_def, mul_assoc, mul_assoc]
  have hvar_conj : IsVar (conj f₁.1 g.1) (g.1 a₁) := (isVar_var f₁.1 (hvar f₁)).conj
  have hvar_inv : IsVar f₁.1⁻¹ a₁ := (isVar_var f₁.1 (hvar f₁)).inv
  have hvar_g₁ : var g₁.1 (hvar g₁) = g.1 a₁ ⊔ a₁ := by
    have hdisj' : g.1 a₁ ⊓ a₁ = ⊥ := by rw [inf_comm]; exact ha₁g_disj
    have hvg₁ : IsVar (conj f₁.1 g.1 * f₁.1⁻¹) (var g₁.1 (hvar g₁)) := by
      rw [← hg₁_eq]
      exact isVar_var g₁.1 (hvar g₁)
    exact isVar_mul_eq_sup_of_disjoint hvar_conj hvar_inv hvg₁ hdisj'
  have hg₁_a₁ : g₁.1 a₁ = a₁ := by
    rw [hg₁_eq, RelIso.mul_apply]
    have h1 : f₁.1⁻¹ a₁ = a₁ := hvar_inv.apply_var
    rw [h1]
    exact hvar_conj.fixes_of_disjoint ha₁g_disj
  have ha₁_le_g₁ : a₁ ≤ var g₁.1 (hvar g₁) := by
    rw [hvar_g₁]; exact le_sup_right
  obtain ⟨b, hb0, hba₁, hbd⟩ :=
    (isVar_var g₁.1 (hvar g₁)).exists_disjoint_of_le ha₁0 ha₁_le_g₁
  obtain ⟨f₂, hf₂1, hf₂b⟩ := hlm b hb0
  let b₂ := var f₂.1 (hvar f₂)
  have hb₂0 : b₂ ≠ ⊥ :=
    (isVar_var f₂.1 (hvar f₂)).ne_one_iff.mp (fun heq => hf₂1 (Subtype.ext heq))
  have hb₂_a₁ : b₂ ≤ a₁ := hf₂b.trans hba₁
  have hb₂_f : b₂ ≤ var f.1 (hvar f) := hb₂_a₁.trans ha₁f
  have hb₂_g₁_disj : b₂ ⊓ g₁.1 b₂ = ⊥ := by
    rw [← le_bot_iff]
    calc
      b₂ ⊓ g₁.1 b₂ ≤ b ⊓ g₁.1 b := inf_le_inf hf₂b (g₁.1.monotone hf₂b)
      _ = ⊥ := hbd
  let g₂ : G := ⟨comm g₁.1 f₂.1, G.mul_mem (G.mul_mem (G.mul_mem g₁.2 f₂.2) (G.inv_mem g₁.2))
    (G.inv_mem f₂.2)⟩
  have hg₂_eq : g₂.1 = conj f₂.1 g₁.1 * f₂.1⁻¹ := by
    change comm g₁.1 f₂.1 = conj f₂.1 g₁.1 * f₂.1⁻¹
    rw [comm_def, conj_def, mul_assoc, mul_assoc]
  have hvar_conj₂ : IsVar (conj f₂.1 g₁.1) (g₁.1 b₂) := (isVar_var f₂.1 (hvar f₂)).conj
  have hvar_inv₂ : IsVar f₂.1⁻¹ b₂ := (isVar_var f₂.1 (hvar f₂)).inv
  have hvar_g₂ : var g₂.1 (hvar g₂) = g₁.1 b₂ ⊔ b₂ := by
    have hdisj' : g₁.1 b₂ ⊓ b₂ = ⊥ := by rw [inf_comm]; exact hb₂_g₁_disj
    have hvg₂ : IsVar (conj f₂.1 g₁.1 * f₂.1⁻¹) (var g₂.1 (hvar g₂)) := by
      rw [← hg₂_eq]
      exact isVar_var g₂.1 (hvar g₂)
    exact isVar_mul_eq_sup_of_disjoint hvar_conj₂ hvar_inv₂ hvg₂ hdisj'
  have hg₂_ne : g₂ ≠ 1 := by
    intro heq
    have hvbot : var g₂.1 (hvar g₂) = ⊥ :=
      (isVar_var g₂.1 (hvar g₂)).eq_one_iff.mp (congrArg Subtype.val heq)
    rw [hvar_g₂, sup_eq_bot_iff] at hvbot
    exact hb₂0 hvbot.2
  have hg₂_le_f : var g₂.1 (hvar g₂) ≤ var f.1 (hvar f) := by
    rw [hvar_g₂]
    refine sup_le ?_ hb₂_f
    calc
      g₁.1 b₂ ≤ g₁.1 a₁ := g₁.1.monotone hb₂_a₁
      _ = a₁ := hg₁_a₁
      _ ≤ var f.1 (hvar f) := ha₁f
  have hcomm_f₁ : f₁ ∈ centralizerElem f' := by
    rw [mem_centralizerElem_iff]
    exact Subtype.ext ((isVar_var f₁.1 (hvar f₁)).commute_of_disjoint (isVar_var f'.1 (hvar f'))
      (le_bot_iff.mp (hdisj ▸ inf_le_inf_right _ ha₁f)))
  have hcomm_f₂ : f₂ ∈ centralizerElem f' := by
    rw [mem_centralizerElem_iff]
    exact Subtype.ext ((isVar_var f₂.1 (hvar f₂)).commute_of_disjoint (isVar_var f'.1 (hvar f'))
      (le_bot_iff.mp (hdisj ▸ inf_le_inf_right _ hb₂_f)))
  have hcomm_g₂ : comm g₂ f' = 1 := by
    rw [comm_eq_one_iff]
    exact Subtype.ext ((isVar_var g₂.1 (hvar g₂)).commute_of_disjoint (isVar_var f'.1 (hvar f'))
      (le_bot_iff.mp (hdisj ▸ inf_le_inf_right _ hg₂_le_f)))
  have hcomm3_eq : comm3 g f₁ f₂ = g₂ := rfl
  refine ⟨f₁, hcomm_f₁, f₂, hcomm_f₂, ?_, ?_⟩
  · rwa [hcomm3_eq]
  · rwa [hcomm3_eq]

/-- **Lemma 3.2(b)** (`lem:phi1-characterization`): If `var(f) ⊓ var((f')^12) ≠ ⊥`, then
`¬ φ₁(f, f')`. -/
theorem not_phi1_of_not_disjoint_var_pow12 {G : Subgroup (B ≃o B)}
    {hvar : ∀ g : G, ∃ v, IsVar g.1 v} (hlm : IsLocallyMoving G hvar) {f f' : G}
    (hne : var f.1 (hvar f) ⊓ var (f' ^ 12).1 (hvar (f' ^ 12)) ≠ ⊥) : ¬ phi1 f f' := by
  intro hphi
  let a := var f.1 (hvar f) ⊓ var (f' ^ 12).1 (hvar (f' ^ 12))
  have ha_pow : ∀ i : Fin 4, a ≤ var (f' ^ (i.1 + 1)).1 (hvar (f' ^ (i.1 + 1))) := by
    intro i
    have hdvd : (i.1 + 1) ∣ 12 := by fin_cases i <;> decide
    have h1 : IsVar (f'.1 ^ (i.1 + 1)) (var (f' ^ (i.1 + 1)).1 (hvar (f' ^ (i.1 + 1)))) := by
      rw [← Subgroup.coe_pow]; exact isVar_var _ _
    have h2 : IsVar (f'.1 ^ 12) (var (f' ^ 12).1 (hvar (f' ^ 12))) := by
      rw [← Subgroup.coe_pow]; exact isVar_var _ _
    have hle := h1.pow_le_of_dvd (Nat.succ_pos i.1) hdvd h2
    exact inf_le_right.trans hle
  obtain ⟨b, hb0, hba, hbd⟩ := IsVar.exists_disjoint_of_le_fin
    (fun i : Fin 4 => isVar_var (f' ^ (i.1 + 1)).1 (hvar (f' ^ (i.1 + 1)))) hne ha_pow
  have hbf : b ≤ var f.1 (hvar f) := hba.trans inf_le_left
  have hdisj5 : Pairwise (fun i j : Fin 5 =>
      (f'.1 ^ (i.1 : ℤ)) b ⊓ (f'.1 ^ (j.1 : ℤ)) b = ⊥) := by
    have hlt : ∀ i j : Fin 5, i < j → (f'.1 ^ (i.1 : ℤ)) b ⊓ (f'.1 ^ (j.1 : ℤ)) b = ⊥ := by
      intro i j hij
      have hdiff_pos : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij
      have hdiff_le : j.1 - i.1 ≤ 4 := by omega
      let idx : Fin 4 := ⟨j.1 - i.1 - 1, by omega⟩
      have hidx_eq : idx.1 + 1 = j.1 - i.1 := by dsimp [idx]; omega
      have hdisj_idx : b ⊓ (f'.1 ^ (j.1 - i.1)) b = ⊥ := by
        simpa [hidx_eq] using hbd idx
      have hpow_j : (f'.1 ^ (j.1 : ℤ)) b = (f'.1 ^ (i.1 : ℤ)) ((f'.1 ^ (j.1 - i.1)) b) := by
        rw [zpow_natCast, zpow_natCast, ← RelIso.mul_apply, ← pow_add,
          Nat.add_sub_of_le (Nat.le_of_lt hij)]
      rw [hpow_j, ← map_inf, zpow_natCast, hdisj_idx, (f'.1 ^ i.1).map_bot]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · exact hlt i j hlt_ij
    · rw [inf_comm]; exact hlt j i hgt_ij
  obtain ⟨g, hgb, hgf⟩ := local_moving_tools_d hlm hb0 hbf
  change var g.1 (hvar g) ≤ b at hgb
  obtain ⟨f₁, hf₁, f₂, hf₂, hg₂_ne, hg₂_comm⟩ := hphi g hgf
  let g₁ := comm g f₁
  let g₂ := comm g₁ f₂
  change g₂ ≠ 1 at hg₂_ne
  change comm g₂ f' = 1 at hg₂_comm
  rw [comm_eq_one_iff] at hg₂_comm
  have hvg₁ : var g₁.1 (hvar g₁) ≤ b ⊔ f₁.1 b := by
    have h1 := (isVar_var g.1 (hvar g)).comm_le (isVar_var g₁.1 (hvar g₁))
    exact h1.trans (sup_le_sup hgb (f₁.1.monotone hgb))
  have hvg₂ : var g₂.1 (hvar g₂) ≤ b ⊔ f₁.1 b ⊔ (f₂.1 b ⊔ (f₂ * f₁).1 b) := by
    have h2 := (isVar_var g₁.1 (hvar g₁)).comm_le (isVar_var g₂.1 (hvar g₂))
    have hf₂_le : f₂.1 (var g₁.1 (hvar g₁)) ≤ f₂.1 b ⊔ (f₂ * f₁).1 b := by
      calc
        f₂.1 (var g₁.1 (hvar g₁)) ≤ f₂.1 (b ⊔ f₁.1 b) := f₂.1.monotone hvg₁
        _ = f₂.1 b ⊔ f₂.1 (f₁.1 b) := map_sup f₂.1 _ _
        _ = f₂.1 b ⊔ (f₂ * f₁).1 b := rfl
    exact h2.trans (sup_le_sup hvg₁ hf₂_le)
  let Q : Fin 4 → G := ![1, f₁, f₂, f₂ * f₁]
  have hQ0 : (Q 0).1 b = b := rfl
  have hQ1 : (Q 1).1 b = f₁.1 b := rfl
  have hQ2 : (Q 2).1 b = f₂.1 b := rfl
  have hQ3 : (Q 3).1 b = (f₂ * f₁).1 b := rfl
  have hvg₂_ne : var g₂.1 (hvar g₂) ≠ ⊥ :=
    (isVar_var g₂.1 (hvar g₂)).ne_one_iff.mp (fun heq => hg₂_ne (Subtype.ext heq))
  have hex_q : ∃ q : Fin 4, var g₂.1 (hvar g₂) ⊓ (Q q).1 b ≠ ⊥ := by
    by_contra hnone
    push Not at hnone
    have h0 := hnone 0
    have h1 := hnone 1
    have h2 := hnone 2
    have h3 := hnone 3
    rw [hQ0] at h0
    rw [hQ1] at h1
    rw [hQ2] at h2
    rw [hQ3] at h3
    have hbot : var g₂.1 (hvar g₂) ⊓ (b ⊔ f₁.1 b ⊔ (f₂.1 b ⊔ (f₂ * f₁).1 b)) = ⊥ := by
      rw [inf_sup_left, inf_sup_left, inf_sup_left, h0, h1, h2, h3, sup_idem, sup_idem]
    rw [inf_eq_left.mpr hvg₂] at hbot
    exact hvg₂_ne hbot
  obtain ⟨q, hqc⟩ := hex_q
  let c := var g₂.1 (hvar g₂) ⊓ (Q q).1 b
  let d := (Q q).1⁻¹ c
  have hd0 : d ≠ ⊥ := fun hbot => hqc (by
    have := congrArg (Q q).1 hbot
    simpa [d, c] using this)
  have hdb : d ≤ b := by
    have hc_le : c ≤ (Q q).1 b := inf_le_right
    have := (Q q).1⁻¹.monotone hc_le
    simpa [d] using this
  have hQ_comm : ∀ r : Fin 4, Q r * f' = f' * Q r := by
    intro r
    rw [mem_centralizerElem_iff] at hf₁ hf₂
    fin_cases r
    · simp [Q]
    · exact hf₁
    · exact hf₂
    · change (f₂ * f₁) * f' = f' * (f₂ * f₁)
      calc
        f₂ * f₁ * f' = f₂ * (f₁ * f') := mul_assoc _ _ _
        _ = f₂ * (f' * f₁) := by rw [hf₁]
        _ = f₂ * f' * f₁ := (mul_assoc _ _ _).symm
        _ = f' * f₂ * f₁ := by rw [hf₂]
        _ = f' * (f₂ * f₁) := mul_assoc _ _ _
  have hQ_inv_comm : ∀ k : ℤ, (Q q).1⁻¹ * (f'.1 ^ k) = (f'.1 ^ k) * (Q q).1⁻¹ := by
    intro k
    have h1 : (Q q)⁻¹ * f' = f' * (Q q)⁻¹ := by
      have hq := hQ_comm q
      calc
        (Q q)⁻¹ * f' = (Q q)⁻¹ * (f' * Q q) * (Q q)⁻¹ := by simp [mul_assoc]
        _ = (Q q)⁻¹ * (Q q * f') * (Q q)⁻¹ := by rw [hq]
        _ = f' * (Q q)⁻¹ := by simp
    have h2 : (Q q).1⁻¹ * f'.1 = f'.1 * (Q q).1⁻¹ := congrArg Subtype.val h1
    exact Commute.zpow_right h2 k
  have hf'_inv_vg₂ : ∀ k : ℕ, (f'.1 ^ (k : ℤ)) (var g₂.1 (hvar g₂)) = var g₂.1 (hvar g₂) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, RelIso.mul_apply,
        isVar_apply_eq_of_commute (isVar_var g₂.1 (hvar g₂)) (congrArg Subtype.val hg₂_comm), ih]
  have hcover : Finset.univ.sup (fun i : Fin 5 => (f'.1 ^ (i.1 : ℤ)) d) ≤
      Finset.univ.sup (fun r : Fin 4 => ((Q q)⁻¹ * Q r).1 b) := by
    refine Finset.sup_le fun i _ => ?_
    have hc_vg₂ : c ≤ var g₂.1 (hvar g₂) := inf_le_left
    have h1 : (f'.1 ^ (i.1 : ℤ)) d = (Q q).1⁻¹ ((f'.1 ^ (i.1 : ℤ)) c) := by
      dsimp [d]
      rw [← RelIso.mul_apply, ← hQ_inv_comm i.1, RelIso.mul_apply]
    have h2 : (f'.1 ^ (i.1 : ℤ)) c ≤ var g₂.1 (hvar g₂) := by
      calc
        (f'.1 ^ (i.1 : ℤ)) c ≤ (f'.1 ^ (i.1 : ℤ)) (var g₂.1 (hvar g₂)) :=
          (f'.1 ^ (i.1 : ℤ)).monotone hc_vg₂
        _ = var g₂.1 (hvar g₂) := hf'_inv_vg₂ i.1
    have h3 : (Q q).1⁻¹ (var g₂.1 (hvar g₂)) ≤
        Finset.univ.sup (fun r : Fin 4 => ((Q q)⁻¹ * Q r).1 b) := by
      have h4 := (Q q).1⁻¹.monotone hvg₂
      rw [map_sup, map_sup, map_sup] at h4
      have hs0 : (Q q).1⁻¹ b = ((Q q)⁻¹ * Q 0).1 b := by simp [Q]
      have hs1 : (Q q).1⁻¹ (f₁.1 b) = ((Q q)⁻¹ * Q 1).1 b := by simp [Q]
      have hs2 : (Q q).1⁻¹ (f₂.1 b) = ((Q q)⁻¹ * Q 2).1 b := by simp [Q]
      have hs3 : (Q q).1⁻¹ ((f₂ * f₁).1 b) = ((Q q)⁻¹ * Q 3).1 b := by simp [Q]
      rw [hs0, hs1, hs2, hs3] at h4
      let F : Fin 4 → B := fun r => ((Q q)⁻¹ * Q r).1 b
      refine h4.trans (sup_le (sup_le (Finset.le_sup (f := F) (Finset.mem_univ (0 : Fin 4)))
        (Finset.le_sup (f := F) (Finset.mem_univ (1 : Fin 4))))
        (sup_le (Finset.le_sup (f := F) (Finset.mem_univ (2 : Fin 4)))
        (Finset.le_sup (f := F) (Finset.mem_univ (3 : Fin 4)))))
    rw [h1]
    exact ((Q q).1⁻¹.monotone h2).trans h3
  have hZ : ∀ r : Fin 4, ((Q q)⁻¹ * Q r).1 * f'.1 = f'.1 * ((Q q)⁻¹ * Q r).1 := by
    intro r
    have hq_inv : (Q q)⁻¹ * f' = f' * (Q q)⁻¹ := by
      have hq := hQ_comm q
      calc
        (Q q)⁻¹ * f' = (Q q)⁻¹ * (f' * Q q) * (Q q)⁻¹ := by simp [mul_assoc]
        _ = (Q q)⁻¹ * (Q q * f') * (Q q)⁻¹ := by rw [hq]
        _ = f' * (Q q)⁻¹ := by simp
    have hr : (Q q)⁻¹ * Q r * f' = f' * ((Q q)⁻¹ * Q r) := by
      calc
        (Q q)⁻¹ * Q r * f' = (Q q)⁻¹ * (Q r * f') := mul_assoc _ _ _
        _ = (Q q)⁻¹ * (f' * Q r) := by rw [hQ_comm r]
        _ = (Q q)⁻¹ * f' * Q r := (mul_assoc _ _ _).symm
        _ = f' * (Q q)⁻¹ * Q r := by rw [hq_inv]
        _ = f' * ((Q q)⁻¹ * Q r) := mul_assoc _ _ _
    exact congrArg Subtype.val hr
  exact centralizer_cover hdisj5 hZ hd0 hdb hcover

/-- Equation (4) (`eq:V-support`): `V(f) = Sp_G(var(f))`. -/
theorem V_eq_sp {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) (f : G) :
    V f = Sp G hvar (var f.1 (hvar f)) := by
  ext u
  constructor
  · intro hu
    change var u.1 (hvar u) ≤ var f.1 (hvar f)
    by_contra hnot
    let d := var u.1 (hvar u) ⊓ (var f.1 (hvar f))ᶜ
    have hd0 : d ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by
      rwa [sdiff_eq]))
    have hdu : d ≤ var u.1 (hvar u) := inf_le_left
    have hdf_compl : d ≤ (var f.1 (hvar f))ᶜ := inf_le_right
    obtain ⟨f', c₀, hc₀0, _, hf'd, hdisj⟩ :=
      exists_disjoint_iterates_of_locallyMoving hlm 12 (by omega) hd0
    have hf'12_ne : f' ^ 12 ≠ 1 := by
      intro heq
      have hdisj0_12 : (f'.1 ^ 0) c₀ ⊓ (f'.1 ^ 12) c₀ = ⊥ :=
        hdisj (show (0 : Fin 13) ≠ 12 by decide)
      have hpow12 : f'.1 ^ 12 = 1 := by rw [← Subgroup.coe_pow, heq, Subgroup.coe_one]
      rw [pow_zero, hpow12, RelIso.one_apply, inf_idem] at hdisj0_12
      exact hc₀0 hdisj0_12
    let c := var (f' ^ 12).1 (hvar (f' ^ 12))
    have hc0 : c ≠ ⊥ :=
      (isVar_var (f' ^ 12).1 (hvar (f' ^ 12))).ne_one_iff.mp (fun heq => hf'12_ne (Subtype.ext heq))
    have hcf' : c ≤ var f'.1 (hvar f') := by
      have h1 : IsVar (f'.1 ^ 1) (var f'.1 (hvar f')) := by
        rw [pow_one]; exact isVar_var _ _
      have h2 : IsVar (f'.1 ^ 12) c := by
        rw [← Subgroup.coe_pow]; exact isVar_var _ _
      exact h1.pow_le_of_dvd (by decide) (by decide) h2
    have hcd : c ≤ d := hcf'.trans hf'd
    have hcu : c ≤ var u.1 (hvar u) := hcd.trans hdu
    obtain ⟨h, hhc, hcomm⟩ := local_moving_tools_c hlm hc0 le_rfl hcu
    change var h.1 (hvar h) ≤ c at hhc
    let x : G := ⟨conj f'.1 h.1, G.mul_mem (G.mul_mem h.2 f'.2) (G.inv_mem h.2)⟩
    have hhd : h.1 d = d := (isVar_var h.1 (hvar h)).apply_eq_self_of_le (hhc.trans hcd)
    have hvx : var x.1 (hvar x) ≤ d := by
      have h1 : var x.1 (hvar x) = h.1 (var f'.1 (hvar f')) :=
        (isVar_var x.1 (hvar x)).unique (isVar_var f'.1 (hvar f')).conj
      rw [h1]
      calc
        h.1 (var f'.1 (hvar f')) ≤ h.1 d := h.1.monotone hf'd
        _ = d := hhd
    have hx_disj : var f.1 (hvar f) ⊓ var x.1 (hvar x) = ⊥ := by
      rw [← le_bot_iff]
      calc
        var f.1 (hvar f) ⊓ var x.1 (hvar x) ≤ var f.1 (hvar f) ⊓ d :=
          inf_le_inf_left _ hvx
        _ ≤ var f.1 (hvar f) ⊓ (var f.1 (hvar f))ᶜ := inf_le_inf_left _ hdf_compl
        _ = ⊥ := inf_compl_eq_bot
    have hxD1 : x ∈ D1 f := phi1_of_disjoint_var hlm hx_disj
    have hux : u * (x ^ 12) = (x ^ 12) * u := hu (x ^ 12) ⟨x, hxD1, rfl⟩
    have hx12 : x ^ 12 = ⟨conj (f' ^ 12).1 h.1,
        G.mul_mem (G.mul_mem h.2 (f' ^ 12).2) (G.inv_mem h.2)⟩ := by
      apply Subtype.ext
      change (conj f'.1 h.1) ^ 12 = conj ((f' ^ 12).1) h.1
      rw [conj_pow]
      rfl
    rw [hx12] at hux
    exact hcomm (comm_eq_one_iff.mpr hux.symm)
  · intro hu
    rintro y ⟨f', hf', rfl⟩
    have hdisj : var f.1 (hvar f) ⊓ var (f' ^ 12).1 (hvar (f' ^ 12)) = ⊥ := by
      by_contra hne
      exact not_phi1_of_not_disjoint_var_pow12 hlm hne hf'
    have hdisj_u : var u.1 (hvar u) ⊓ var (f' ^ 12).1 (hvar (f' ^ 12)) = ⊥ :=
      le_bot_iff.mp (hdisj ▸ inf_le_inf_right _ hu)
    exact Subtype.ext ((isVar_var u.1 (hvar u)).commute_of_disjoint
      (isVar_var (f' ^ 12).1 (hvar (f' ^ 12))) hdisj_u)

/-- **Theorem 3.3** (`thm:support-order`): `φ_≤(f, g) ↔ var(f) ≤ var(g)`. -/
theorem phiLe_iff_var_le {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) (f g : G) :
    phiLe f g ↔ var f.1 (hvar f) ≤ var g.1 (hvar g) := by
  rw [phiLe_iff, V_eq_sp hlm, V_eq_sp hlm]
  constructor
  · intro hsub
    by_contra hnot
    let a := var f.1 (hvar f) ⊓ (var g.1 (hvar g))ᶜ
    have ha0 : a ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
    obtain ⟨h, hh1, hha⟩ := hlm a ha0
    have hhf : h ∈ Sp G hvar (var f.1 (hvar f)) := hha.trans inf_le_left
    have hhg : h ∈ Sp G hvar (var g.1 (hvar g)) := hsub hhf
    have hh0 : var h.1 (hvar h) = ⊥ := by
      rw [← le_bot_iff]
      calc
        var h.1 (hvar h) ≤ var g.1 (hvar g) ⊓ a := le_inf hhg hha
        _ ≤ var g.1 (hvar g) ⊓ (var g.1 (hvar g))ᶜ := inf_le_inf_left _ inf_le_right
        _ = ⊥ := inf_compl_eq_bot
    exact hh1 (Subtype.ext ((isVar_var h.1 (hvar h)).eq_one_iff.mpr hh0))
  · intro hfg u hu
    exact hu.trans hfg

/-- **Corollary 3.4** (`cor:support-equality`): `φ_=(f, g) ↔ var(f) = var(g)`. -/
theorem phiEq_iff_var_eq {G : Subgroup (B ≃o B)} {hvar : ∀ g : G, ∃ v, IsVar g.1 v}
    (hlm : IsLocallyMoving G hvar) (f g : G) :
    phiEq f g ↔ var f.1 (hvar f) = var g.1 (hvar g) := by
  rw [phiEq_iff, phiLe_iff_var_le hlm, phiLe_iff_var_le hlm, le_antisymm_iff]

end LocallyMovingTheory

/-! ### Rubin's Reconstruction Theorem for Complete Boolean Algebras -/

section RubinReconstruction

/-- **Rubin's Reconstruction Theorem** (for complete Boolean algebras): If `G₁ ≤ Aut(B₁)` and
`G₂ ≤ Aut(B₂)` are locally moving subgroups of complete Boolean algebras and `Φ : G₁ ≃* G₂` is a
group isomorphism, then `B₁ ≃o B₂`. -/
@[nolint defsWithUnderscore]
noncomputable def rubinOrderIso {B₁ B₂ : Type*}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {G₁ : Subgroup (B₁ ≃o B₁)} {G₂ : Subgroup (B₂ ≃o B₂)}
    (h₁ : IsLocallyMovingComplete G₁) (h₂ : IsLocallyMovingComplete G₂)
    (Φ : G₁ ≃* G₂) : B₁ ≃o B₂ :=
  let var₁ : G₁ → B₁ := fun g => var g.1 (exists_isVar_of_complete g.1)
  let var₂ : G₂ → B₂ := fun g => var g.1 (exists_isVar_of_complete g.1)
  let ψ : B₁ → B₂ := fun a => sSup { v : B₂ | ∃ g : G₁, var₁ g ≤ a ∧ var₂ (Φ g) = v }
  let ψ' : B₂ → B₁ := fun b => sSup { v : B₁ | ∃ k : G₂, var₂ k ≤ b ∧ var₁ (Φ.symm k) = v }
  have hψ_var : ∀ f : G₁, ψ (var₁ f) = var₂ (Φ f) := fun f => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨g, hg, rfl⟩
      rw [← phiLe_iff_var_le h₂, phiLe_map_iff, phiLe_iff_var_le h₁]
      exact hg
    · exact le_sSup ⟨f, le_rfl, rfl⟩
  have hψ'_var : ∀ k : G₂, ψ' (var₂ k) = var₁ (Φ.symm k) := fun k => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨g, hg, rfl⟩
      rw [← phiLe_iff_var_le h₁, ← phiLe_map_iff Φ, Φ.apply_symm_apply, Φ.apply_symm_apply,
        phiLe_iff_var_le h₂]
      exact hg
    · exact le_sSup ⟨k, le_rfl, rfl⟩
  have hmono : ∀ {a b : B₁}, a ≤ b → ψ a ≤ ψ b := fun {a b} hab =>
    sSup_le_sSup (fun v ⟨g, hg, hv⟩ => ⟨g, hg.trans hab, hv⟩)
  have hmono' : ∀ {a b : B₂}, a ≤ b → ψ' a ≤ ψ' b := fun {a b} hab =>
    sSup_le_sSup (fun v ⟨k, hk, hv⟩ => ⟨k, hk.trans hab, hv⟩)
  have hdense₁ : ∀ a : B₁, sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v } = a := fun a => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨g, hg, rfl⟩
      exact hg
    · by_contra hnot
      let d := a ⊓ (sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v })ᶜ
      have hd0 : d ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
      obtain ⟨g, hg1, hgd⟩ := h₁ d hd0
      have hga : var₁ g ≤ a := hgd.trans inf_le_left
      have hg_le : var₁ g ≤ sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v } :=
        le_sSup ⟨g, hga, rfl⟩
      have hbot : var₁ g = ⊥ := by
        rw [← le_bot_iff]
        calc
          var₁ g ≤ sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v } ⊓ d := le_inf hg_le hgd
          _ ≤ sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v } ⊓
              (sSup { v : B₁ | ∃ g : G₁, var₁ g ≤ a ∧ var₁ g = v })ᶜ :=
            inf_le_inf_left _ inf_le_right
          _ = ⊥ := inf_compl_eq_bot
      exact hg1 (Subtype.ext ((isVar_var g.1 (exists_isVar_of_complete g.1)).eq_one_iff.mpr hbot))
  have hdense₂ : ∀ b : B₂, sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v } = b := fun b => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨k, hk, rfl⟩
      exact hk
    · by_contra hnot
      let d := b ⊓ (sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v })ᶜ
      have hd0 : d ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
      obtain ⟨k, hk1, hkd⟩ := h₂ d hd0
      have hkb : var₂ k ≤ b := hkd.trans inf_le_left
      have hk_le : var₂ k ≤ sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v } :=
        le_sSup ⟨k, hkb, rfl⟩
      have hbot : var₂ k = ⊥ := by
        rw [← le_bot_iff]
        calc
          var₂ k ≤ sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v } ⊓ d := le_inf hk_le hkd
          _ ≤ sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v } ⊓
              (sSup { v : B₂ | ∃ k : G₂, var₂ k ≤ b ∧ var₂ k = v })ᶜ :=
            inf_le_inf_left _ inf_le_right
          _ = ⊥ := inf_compl_eq_bot
      exact hk1 (Subtype.ext ((isVar_var k.1 (exists_isVar_of_complete k.1)).eq_one_iff.mpr hbot))
  have hleft : ∀ a : B₁, ψ' (ψ a) = a := fun a => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨k, hk, rfl⟩
      by_contra hnot
      let d := var₁ (Φ.symm k) ⊓ aᶜ
      have hd0 : d ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
      obtain ⟨f, hf1, hfd⟩ := h₁ d hd0
      have hf_le_k : var₁ f ≤ var₁ (Φ.symm k) := hfd.trans inf_le_left
      have hf_le_ac : var₁ f ≤ aᶜ := hfd.trans inf_le_right
      have hΦf_le_k : var₂ (Φ f) ≤ var₂ k := by
        rw [← phiLe_iff_var_le h₂, ← Φ.apply_symm_apply k, phiLe_map_iff, phiLe_iff_var_le h₁]
        exact hf_le_k
      have hΦf_le_ψa : var₂ (Φ f) ≤ ψ a := hΦf_le_k.trans hk
      have hΦf_ne : var₂ (Φ f) ≠ ⊥ :=
        (isVar_var (Φ f).1 (exists_isVar_of_complete (Φ f).1)).ne_one_iff.mp (fun heq => by
          have h1 : Φ f = 1 := Subtype.ext heq
          exact hf1 (Φ.injective (by simpa using h1)))
      have hex_meet : ∃ g : G₁, var₁ g ≤ a ∧ var₂ (Φ f) ⊓ var₂ (Φ g) ≠ ⊥ := by
        by_contra hnone
        push Not at hnone
        have hinf_sup : var₂ (Φ f) ⊓ ψ a = ⊥ := by
          dsimp [ψ]
          rw [inf_sSup_eq]
          refine iSup₂_eq_bot.mpr ?_
          rintro v ⟨g, hg, rfl⟩
          exact hnone g hg
        rw [inf_eq_left.mpr hΦf_le_ψa] at hinf_sup
        exact hΦf_ne hinf_sup
      obtain ⟨g, hga, hmeet⟩ := hex_meet
      obtain ⟨m, hm1, hmle⟩ := h₂ (var₂ (Φ f) ⊓ var₂ (Φ g)) hmeet
      have hm_f : var₁ (Φ.symm m) ≤ var₁ f := by
        rw [← phiLe_iff_var_le h₁, ← phiLe_map_iff Φ, Φ.apply_symm_apply, phiLe_iff_var_le h₂]
        exact hmle.trans inf_le_left
      have hm_g : var₁ (Φ.symm m) ≤ var₁ g := by
        rw [← phiLe_iff_var_le h₁, ← phiLe_map_iff Φ, Φ.apply_symm_apply, phiLe_iff_var_le h₂]
        exact hmle.trans inf_le_right
      have hm_bot : var₁ (Φ.symm m) = ⊥ := by
        rw [← le_bot_iff]
        calc
          var₁ (Φ.symm m) ≤ var₁ g ⊓ var₁ f := le_inf hm_g hm_f
          _ ≤ a ⊓ aᶜ := inf_le_inf hga hf_le_ac
          _ = ⊥ := inf_compl_eq_bot
      have hm_symm_one : Φ.symm m = 1 :=
        Subtype.ext ((isVar_var (Φ.symm m).1 (exists_isVar_of_complete (Φ.symm m).1)).eq_one_iff.mpr
          hm_bot)
      exact hm1 (Φ.symm.injective (by simpa using hm_symm_one))
    · nth_rw 1 [← hdense₁ a]
      refine sSup_le ?_
      rintro v ⟨g, hg, rfl⟩
      calc
        var₁ g = var₁ (Φ.symm (Φ g)) := by rw [Φ.symm_apply_apply]
        _ = ψ' (var₂ (Φ g)) := (hψ'_var (Φ g)).symm
        _ = ψ' (ψ (var₁ g)) := by rw [hψ_var g]
        _ ≤ ψ' (ψ a) := hmono' (hmono hg)
  have hright : ∀ b : B₂, ψ (ψ' b) = b := fun b => by
    apply le_antisymm
    · refine sSup_le ?_
      rintro v ⟨g, hg, rfl⟩
      by_contra hnot
      let d := var₂ (Φ g) ⊓ bᶜ
      have hd0 : d ≠ ⊥ := fun hbot => hnot (sdiff_eq_bot_iff.mp (by rwa [sdiff_eq]))
      obtain ⟨k, hk1, hkd⟩ := h₂ d hd0
      have hk_le_g : var₂ k ≤ var₂ (Φ g) := hkd.trans inf_le_left
      have hk_le_bc : var₂ k ≤ bᶜ := hkd.trans inf_le_right
      have hsymm_k_le : var₁ (Φ.symm k) ≤ var₁ g := by
        rw [← phiLe_iff_var_le h₁, ← phiLe_map_iff Φ, Φ.apply_symm_apply, phiLe_iff_var_le h₂]
        exact hk_le_g
      have hsymm_k_le_ψ'b : var₁ (Φ.symm k) ≤ ψ' b := hsymm_k_le.trans hg
      have hsymm_k_ne : var₁ (Φ.symm k) ≠ ⊥ :=
        (isVar_var (Φ.symm k).1 (exists_isVar_of_complete (Φ.symm k).1)).ne_one_iff.mp
          (fun heq => by
            have h1 : Φ.symm k = 1 := Subtype.ext heq
            exact hk1 (Φ.symm.injective (by simpa using h1)))
      have hex_meet : ∃ k' : G₂, var₂ k' ≤ b ∧ var₁ (Φ.symm k) ⊓ var₁ (Φ.symm k') ≠ ⊥ := by
        by_contra hnone
        push Not at hnone
        have hinf_sup : var₁ (Φ.symm k) ⊓ ψ' b = ⊥ := by
          dsimp [ψ']
          rw [inf_sSup_eq]
          refine iSup₂_eq_bot.mpr ?_
          rintro v ⟨k', hk', rfl⟩
          exact hnone k' hk'
        rw [inf_eq_left.mpr hsymm_k_le_ψ'b] at hinf_sup
        exact hsymm_k_ne hinf_sup
      obtain ⟨k', hk'b, hmeet⟩ := hex_meet
      obtain ⟨m, hm1, hmle⟩ := h₁ (var₁ (Φ.symm k) ⊓ var₁ (Φ.symm k')) hmeet
      have hm_k : var₂ (Φ m) ≤ var₂ k := by
        rw [← phiLe_iff_var_le h₂, ← Φ.apply_symm_apply k, phiLe_map_iff, phiLe_iff_var_le h₁]
        exact hmle.trans inf_le_left
      have hm_k' : var₂ (Φ m) ≤ var₂ k' := by
        rw [← phiLe_iff_var_le h₂, ← Φ.apply_symm_apply k', phiLe_map_iff, phiLe_iff_var_le h₁]
        exact hmle.trans inf_le_right
      have hm_bot : var₂ (Φ m) = ⊥ := by
        rw [← le_bot_iff]
        calc
          var₂ (Φ m) ≤ var₂ k' ⊓ var₂ k := le_inf hm_k' hm_k
          _ ≤ b ⊓ bᶜ := inf_le_inf hk'b hk_le_bc
          _ = ⊥ := inf_compl_eq_bot
      have hm_one : Φ m = 1 :=
        Subtype.ext ((isVar_var (Φ m).1 (exists_isVar_of_complete (Φ m).1)).eq_one_iff.mpr hm_bot)
      exact hm1 (Φ.injective (by simpa using hm_one))
    · nth_rw 1 [← hdense₂ b]
      refine sSup_le ?_
      rintro v ⟨k, hk, rfl⟩
      calc
        var₂ k = var₂ (Φ (Φ.symm k)) := by rw [Φ.apply_symm_apply]
        _ = ψ (var₁ (Φ.symm k)) := (hψ_var (Φ.symm k)).symm
        _ = ψ (ψ' (var₂ k)) := by rw [hψ'_var k]
        _ ≤ ψ (ψ' b) := hmono (hmono' hk)
  { toFun := ψ
    invFun := ψ'
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {a b} => ⟨fun h => by
      have h' : ψ' (ψ a) ≤ ψ' (ψ b) := hmono' h
      rwa [hleft a, hleft b] at h', fun h => hmono h⟩ }

end RubinReconstruction

end Papers.arxiv_math_0312472
