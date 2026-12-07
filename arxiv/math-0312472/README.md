# Formalization of `arXiv:math/0312472v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pietro Ursino's paper *"Comparing the Automorphism Group of the Measure Algebra with Some Groups Related to the Infinite Permutation Group of the Natural Numbers"*. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Comparing the Automorphism Group of the Measure Algebra with Some Groups Related to the Infinite Permutation Group of the Natural Numbers*
- **Author(s)**: Pietro Ursino
- **Copyright**: Copyright © 2003 Pietro Ursino (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/math/0312472> (`arXiv:math/0312472v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Correspondence

| Source Reference | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 1.1 (`ComparingAutomorphisms3.tex:81`) | Neither $\operatorname{Aut}(\mathcal{M})$ nor $\operatorname{MPAut}(\mathcal{M})$ is isomorphic to $T_\omega^*$ or $S_\omega^*$ | `Papers.arxiv_math_0312472.main_intro` |
| Definition 2.1 (`ComparingAutomorphisms3.tex:92`) | Support `var`, fixed ideal `fix`, `Sp`, `SpStar`, centralizer, conjugation, commutators | `Papers.arxiv_math_0312472.{IsVar,IsFix,var,fix,Sp,SpStar,centralizerSet,centralizerElem,conj,comm,comm3}` |
| Lemma 2.2 (`ComparingAutomorphisms3.tex:119`) | Variation and fixpoint support of a near permutation $f_p$ | `Papers.arxiv_math_0312472.near_permutation_support` |
| Equations (1)–(3) (`ComparingAutomorphisms3.tex:144`) | Support of conjugate, product (disjoint supports), and commutator | `Papers.arxiv_math_0312472.{IsVar.conj,IsVar.mul_le,IsVar.comm_le}` |
| Proposition 2.3 (`ComparingAutomorphisms3.tex:151`) | Joint disjoint witnesses and cyclic partitions of support for $\operatorname{Aut}(\mathcal{M}), \operatorname{MPAut}(\mathcal{M}), T_\omega^*, S_\omega^*$ | `Papers.arxiv_math_0312472.{prop23a_Aut,prop23a_MPAut,prop23b_Aut,prop23b_MPAut,prop23a_TωStar,prop23a_SωStar,prop23b_TωStar,prop23b_SωStar}` |
| Definition 3.1 (`ComparingAutomorphisms3.tex:180`) | Pure group-theoretic formulas $\varphi_1, D_1, V, \varphi_\le, \varphi_=$ | `Papers.arxiv_math_0312472.{phi1,D1,V,phiLe,phiEq}` |
| Lemma 3.2 (`ComparingAutomorphisms3.tex:204`) | Disjoint support implies $\varphi_1$; overlapping $12$th power refutes $\varphi_1$ | `Papers.arxiv_math_0312472.{phi1_of_disjoint_var,not_phi1_of_not_disjoint_var_pow12}` |
| Theorem 3.3 (`ComparingAutomorphisms3.tex:214`) | $\varphi_\le(f, g) \iff \operatorname{var}(f) \le \operatorname{var}(g)$ | `Papers.arxiv_math_0312472.{phiLe_iff_var_le,phiLe_iff_var_le_Aut,phiLe_iff_var_le_MPAut,phiLe_iff_var_le_TωStar,phiLe_iff_var_le_SωStar}` |
| Corollary 3.4 (`ComparingAutomorphisms3.tex:218`) | $\varphi_=(f, g) \iff \operatorname{var}(f) = \operatorname{var}(g)$ | `Papers.arxiv_math_0312472.{phiEq_iff_var_eq,phiEq_iff_var_eq_Aut,phiEq_iff_var_eq_MPAut,phiEq_iff_var_eq_TωStar,phiEq_iff_var_eq_SωStar}` |
| Lemma 4.1 (`ComparingAutomorphisms3.tex:229`) | Strictly increasing $\omega_1$-chain in $\mathcal{P}(\mathbb{N})/\mathrm{fin}$ | `Papers.arxiv_math_0312472.omega1_chain_powNatModFin` |
| Theorem 4.2 (`ComparingAutomorphisms3.tex:271`) | Generalization via Rubin's reconstruction theorem for complete atomless Boolean algebras with no $\omega_1$-chain | `Papers.arxiv_math_0312472.{rubinOrderIso,rubin_generalization}` |
| Lemma A.1 (`ComparingAutomorphisms3.tex:288`) | Centralizer covering lemma | `Papers.arxiv_math_0312472.centralizer_cover` |
| Lemma A.2 (`ComparingAutomorphisms3.tex:363`) | Local-moving support tools (parts (a)–(d)) | `Papers.arxiv_math_0312472.{IsVar.exists_disjoint_of_le_fin,exists_disjoint_iterates_of_locallyMoving,local_moving_tools_c,local_moving_tools_d}` |
| Equation (4) (`ComparingAutomorphisms3.tex:393`) | $V(f) = \operatorname{Sp}_G(\operatorname{var}(f))$ | `Papers.arxiv_math_0312472.V_eq_sp` |

## Module Structure

- `Papers/arxiv_math_0312472/Defs.lean`: Automorphism groups (`AutMeasureAlgebra`, `MPAutMeasureAlgebra`, `TωStar`, `SωStar`), support predicates (`IsVar`, `IsFix`, `var`, `fix`), group-theoretic predicates (`phi1`, `D1`, `V`, `phiLe`, `phiEq`), Equations (1)–(3), and Appendix Lemma A.1 (`centralizer_cover`).
- `Papers/arxiv_math_0312472/GroupSupport.lean`: Abstract locally moving theory, Appendix Lemma A.2, Lemma 3.2, Equation (4), Theorem 3.3, Corollary 3.4, and Rubin's reconstruction theorem (`rubinOrderIso`) for complete Boolean algebras.
- `Papers/arxiv_math_0312472/NearPermutations.lean`: Lemma 2.2 (`near_permutation_support`), Proposition 2.3 and Theorem 3.3 / Corollary 3.4 for $T_\omega^*$ and $S_\omega^*$, and Dedekind–MacNeille completion `PowNatModFinCompletion` with locally moving extensions `TωStarHat` and `SωStarHat`.
- `Papers/arxiv_math_0312472/MeasureAlgebraSupport.lean`: Proposition 2.3 (via cyclic interval shifts), local movement, Theorem 3.3 / Corollary 3.4 for $\operatorname{Aut}(\mathcal{M})$ and $\operatorname{MPAut}(\mathcal{M})$, and countable chain condition implying no $\omega_1$-chain (`no_omega1_chain_lebesgue`).
- `Papers/arxiv_math_0312472/Main.lean`: Lemma 4.1 (`omega1_chain_powNatModFin`), Theorem 1.1 (`main_intro`), Theorem 4.2 (`rubin_generalization`), and unconditional non-vacuity witnesses (`witness_lebesgue_MPAut_satisfies_rubin`, `witness_nontrivial_groups`).

## Formalization Notes

- In `rubin_generalization` (Theorem 4.2), the paper assumes $\mathbb{B}$ is a complete atomless Boolean algebra; the formal statement retains `[BooleanAlgebra.IsAtomless B]` for 1-to-1 fidelity with the source, while `rubinOrderIso` itself holds for arbitrary complete Boolean algebras with locally moving subgroups (the reconstruction step does not require atomlessness).
- In `Defs.lean`, `MPAutMeasureAlgebra` is realized as a subgroup of `LebesgueMeasureAlgebra ≃o LebesgueMeasureAlgebra` and linked via `mpAutMulEquiv` to `(MeasureTheory.MeasureAlgebraAut volume)ᵐᵒᵖ`, accounting for opposite multiplication convention (`(f * g) a = f (g a)` vs. `MeasureAlgebraAut` composition).
