# Second Numerical Index of Hilbert-Valued Function Spaces (Lean 4)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization checking **32 compared declarations** (14 theorems, 7 propositions, 9 corollaries, 2 lemmas; 30 main claims marked `is_main: true` in `SecondNumericalIndexHilbertFunctionSpaces/fidelity.json` and 2 supporting lemmas: `isFSpace_of_isBasicallyDisconnected`, `isFSpace_no_nonIsolated_gDelta`) across Claims `CL-01`–`CL-07` on the second numerical index $n'(X)$ of real Hilbert-valued function and sequence spaces:

- **Arbitrary real Hilbert $H$ ($\dim H \ge 2$):** $n'(X) = c := \sqrt{243/343} = 9\sqrt{21}/49$ with contractive projection onto $Z(X)$ for $c_0(\Gamma, H)$, $\ell_\infty(\Gamma, H)$, and $\ell_1(\Gamma, H)$ ($|\Gamma| \ge 2$; $n' = 1$ when $|\Gamma| = 1$), finite Hausdorff $K$ ($|K| \ge 2$), universal upper bound $n'(C(K, H)) \le c$ ($|K| \ge 2$), and $n'(L_1(\mu, H)) \le c$ ($\dim L_1(\mu, \mathbb{R}) \ge 2$; $n' = 1$ when rank $1$).
- **Separable real Hilbert $H$ ($\dim H \ge 2$):** contractive projection onto $Z(L_1(\mu, H))$ and $n'(L_1(\mu, H)) = n'(L_1(\mu, \mathbb{C})_{\mathbb{R}}) = c$ for arbitrary positive measure $\mu$ ($\dim L_1(\mu, \mathbb{R}) \ge 2$).
- **Finite-dimensional real Hilbert $H$ ($2 \le \dim H < \infty$):** $n'(C(K, H)) \ge 1/2$ ($K \neq \emptyset$); $n'(C(K, H)) = c$ with contractive projection for extremally disconnected $K$ ($|K| \ge 2$, including $\beta\Gamma$ for $|\Gamma| \ge 2$) and $\sigma$-finite $L_\infty(\mu, H)$ ($\dim L_\infty(\mu, \mathbb{R}) \ge 2$, including $L_\infty(\mu, \mathbb{C})_{\mathbb{R}}$); $n'(C(K, H)) = 1/2$ under a retraction/extension criterion realized in ZFC by uncountable cubes, $\alpha(\kappa)$, and the basically disconnected $F$-space $\beta L$; and isometric equivalence `StrongDual ℝ C(K, H)` $\simeq L_1(\mu, H)$ yielding $n'(C(K, H)^*) = c$ ($|K| \ge 2$) and strict dual separation $> 0.3416$ under the retraction criterion or at a non-isolated $G_\delta$ point (the classical tuple vector-measure space $M(K, H)$ and dual projection transfer are proved in writing in the companion paper, not separately compared in `Challenge.lean`).
- **Arbitrary real inner product $H$ and $\dim H = \infty$:** exact Lie algebra $Z(C(K, H))$ of bounded SOT-continuous skew-adjoint multipliers for arbitrary (possibly incomplete) $H$; $n'(C(K, H)) \le 1/2$ for infinite $K$ and $\dim H = \infty$; $n'(C(K, H)) \le 25/\sqrt{2762} < 0.4757$ at a non-isolated $G_\delta$ point; and $n'(c(\ell_2)) > 0.2335$ (isometric transfer to separable $c(H)$ is a written remark).

## Layout

- `READER_CHECKSUMS.json` records a comment-only change in `L1Kantorovich.lean`. The `dossier_sha256` field refers to the Draft 2 dossier (`1c8e1fecd720…`). The Draft 3 dossier matches the current source and Lean receipt byte for byte (`153d21143e69…`). Both versions have the same normalized Lean code digest.
- `Challenge.lean`: Standalone statement-first specification (32 compared declarations, pure term-mode definitions, `sorry` only as theorem placeholders).
- `Solution.lean`: Proved re-export matching `Challenge.lean` and `comparator.json`.
- `comparator.json`: Palomar Comparator manifest listing all 32 compared declaration names and permitted axioms `{propext, Classical.choice, Quot.sound}`.
- `SecondNumericalIndexHilbertFunctionSpaces.lean` & `SecondNumericalIndexHilbertFunctionSpaces/`: 12 core proof modules plus `SecondNumericalIndexHilbertFunctionSpaces/Verify.lean`, `SecondNumericalIndexHilbertFunctionSpaces/Sanity.lean`, and `SecondNumericalIndexHilbertFunctionSpaces/BARRIERS.md`.
- Companion write-up and archive: <https://mathdiscoveries.org/results/second-numerical-index-hilbert-function-spaces>.
- `formalization.yaml`, `.zenodo.json`, `CITATION.cff`: Package metadata.

## Build & Verification

```bash
lake build
lake env lean SecondNumericalIndexHilbertFunctionSpaces/Verify.lean
lake env lean SecondNumericalIndexHilbertFunctionSpaces/Sanity.lean
```

All 32 compared declarations in `Solution.lean` and the proved `SecondNumericalIndexHilbertFunctionSpaces` library compile with zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` intentionally holds 32 Palomar Comparator `sorry` placeholders).

## Prior Work and Antecedents

All Lean proofs in this package are self-contained and carry no external citations as logical axioms. The mathematical definitions, open problems, and precursor results in the literature are:

- S. K. Kim, H. J. Lee, M. Martín, and J. Merí, *On a second numerical index for Banach spaces*, `arXiv:1604.06198` (2016, authors' 22 July 2017 revision; `Zbl 1447.46011`): introduces $n'(X)$ and $Z(X)$, establishes $n'(C(K, \ell_2^2)) \le \sqrt{3}/2$ for compact Hausdorff $K$ with $|K| \ge 2$ (for singleton $K$, $C(K, \ell_2^2) \cong \ell_2^2$ has $n' = 1$) and $1/2 \le n'(H \oplus_\infty H) \le \sqrt{3}/2$ for real Hilbert spaces $H$ with $\dim H \ge 2$ (for $H = \mathbb{R}$, $\ell_\infty^2$ has $Z = \{0\}$ and $n'(\ell_\infty^2) = 1$), and poses Problems 10.4 and 10.6 (renumbered 9.4 and 9.6 in the 2017 revision).
- T. B. Hughes, *The second numerical index of sums of a Hilbert space and a Banach space*, `doi:10.5281/zenodo.24748512` (v3, 2026; unrefereed): establishes the planar inequality, the Hilbert-row lemma, and the sharp constant $c = \sqrt{243/343}$ for two-summand Hilbert sums $H \oplus_\infty H$ and $H \oplus_1 H$ (covering $|\Gamma| = 2$ for arbitrary $\dim H \ge 2$).
- T. B. Hughes, *The second numerical index of $C(K, \ell_2^d)$ and its dual*, `doi:10.5281/zenodo.25377688` (v3, 2026; unrefereed): headline/Lean results for $H = \ell_2^d$ ($d \ge 2$) give $Z(C(K, \ell_2^d))$, $n'(C(K, \ell_2^d)) \ge 1/2$, equality at non-isolated $G_\delta$ points, $n'(\ell_1(\Gamma, \ell_2^d)) \ge 1/\sqrt{2}$, and a negative answer to KLMM Problem 9.4 for countably infinite $K$; its closing section (§7) also includes a written conditional remark deducing $n' = c$ for $\ell_1(\Gamma, \ell_2^d)$ ($|\Gamma| \ge 2$), countably infinite $C(K, \ell_2^d)^*$, finite $|K| \ge 3$, and $c_0(\ell_2^d)$ from written Lemma 20 of `doi:10.5281/zenodo.24748512`, plus a written proof characterizing $Z(C(K, H))$ for any real Hilbert space $H$.
- M. Martín and R. Payá, *Numerical index of vector-valued function spaces*, *Studia Math.* **142** (2000), no. 3, 269–280 (`doi:10.4064/sm-142-3-269-280`): establishes stability of the classical numerical index $n$ under $c_0$-, $\ell_1$-, and $\ell_\infty$-sums (Proposition 1), $C(K, X)$ (Theorem 5), and $L_1(\mu, X)$ (Theorem 8).
- R. J. Fleming and J. E. Jamison, *Classes of operators on vector valued integration spaces* (1977), `doi:10.1017/S1446788700020152`. The Cambridge primary PDF was read in full. Theorem (3.25), p. 133, identifies bounded Hermitian operators on complex $L_p$ over a finite measure space with separable Hilbert fibre (1 ≤ p < ∞, p ≠ 2) as multipliers by essentially bounded self-adjoint fields, weakly measurable on each vector. The real $L_1$ proof is independent.
- R. J. Fleming and J. E. Jamison, *Hermitian operators on $C(X, E)$ and the Banach–Stone theorem*, *Math. Z.* **170** (1980), 77–84 (`doi:10.1007/BF01214713`): Theorem 4 characterizes complex norm-hermitian operators on $C(K, E)$ as pointwise hermitian multipliers.
- Related numerical-radius and Lie-algebra literature reviewed during prior-work screening: S. Dantas, S. K. Kim, H. J. Lee, and M. Mazzitelli, *On various types of density of numerical radius attaining operators*, `arXiv:2010.00280`; D. Garcia, M. Maestre, M. Martin, and O. Roldan, *On the compact operators case of the Bishop-Phelps-Bollobás property for numerical radius*, `arXiv:2102.10937`; H. P. Rosenthal, *The Lie algebra of a Banach space*, Springer Lecture Notes in Mathematics 1166 (1986), pp. 129–157 (`doi:10.1007/BFb0074702`; Scholar snippet read, paywalled full text unread, no result in this package depends on it).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
