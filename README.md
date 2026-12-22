# Inverse generators on conditional bases of Hilbert spaces

Lean 4 formalisation accompanying the note *Inverse generators on conditional bases of Hilbert
spaces: a proof by Parseval's identity, with a formalisation* (`paper/`).

Author: Dmitry Serikov

## Subject and earlier work

Let `y_1 = 1`, `y_{k+1} = y_k² + 1`, let `(φ_k)` be a conditional Schauder basis of a Hilbert space,
and let `A` and `A_cc` be the bounded operators with the eigenvectors `φ_k` and the eigenvalues
`(-1 + i y_k)⁻¹` and `(-1 - i y_k)⁻¹`. H. Zwart
([arXiv:2611.25759](https://arxiv.org/abs/2611.25759)), using ingredients of E. Lorist, M. Meyries and
M. Veraar ([arXiv:2608.06272](https://arxiv.org/abs/2608.06272)), showed that `A⁻¹` and `A_cc⁻¹` do not
both generate `C₀`-semigroups, and remarked that he thinks neither does.

This was answered in an earlier work of the author,
[10.5281/zenodo.25236980](https://doi.org/10.5281/zenodo.25236980) (v1.0.3), where it is proved and
formalised that neither inverse generates, for conditional Schauder bases of every complex Banach
space. The present repository contains

- a short second proof for Hilbert spaces: because the `y_k` are distinct integers (already the
  mechanism via parity at `t = π` in Lorist–Meyries–Veraar and in Zwart, Section 2, Remark (3)), any
  `C₀`-semigroup with these eigenpairs satisfies `S(2π) = e^{-2π} I` and is therefore a group (so
  Zwart's 2010 theorem applies to each inverse separately); Section 2 gives a direct Parseval proof
  over one period with two-sided `ℓ²` estimates of constant `M²`;
- the operators `A` and `A_cc`, their bounded semigroups and their inverses as formal objects;
- an explicit conditional basis of `ℓ²`, so that the theorem has a concrete instance;
- an adaptation of the dyadic argument of G. Garrigós and P. Wojtaszczyk (Indiana Univ. Math. J. 63
  (2014), Section 2) from quasi-greedy bases to Schauder bases of Hilbert spaces, giving explicit
  exponents `γ < 1` in the known bound `C N^γ` (V. I. Gurarii and N. I. Gurarii 1971, R. C. James
  1972) for multipliers on the first `N` vectors, and a consequence for semigroups that are diagonal
  on one basis.

The words `dual-inverse-generator` in the name of the repository refer to Zwart's pair of operators `A` and `A_cc` with
complex conjugate eigenvalues on the same space and the same basis. The adjoint semigroup on the dual space is not considered.

## Results

| Declaration | Statement |
|---|---|
| `riesz_estimates` | if a `C₀`-semigroup `S` on a Hilbert space has generator eigenpairs `(φ_k, a + i n_k)` with distinct integers `n_k` and `‖exp(-at) S(t)‖ ≤ M` on `[0, 2π]`, then `M⁻² ∑‖α_k φ_k‖² ≤ ‖∑ α_k φ_k‖² ≤ M² ∑‖α_k φ_k‖²` |
| `isUnconditional_of_semigroup` | a Schauder basis consisting of such eigenvectors is unconditional |
| `both_inverses_fail` | for a conditional Schauder basis: `A`, `A_cc` are bounded, injective, with dense range and bounded semigroups; no `C₀`-semigroup has a generator extending `A⁻¹` or `A_cc⁻¹` |
| `inverseGraph_eq_closure` | the inverse of `A` is the closure of its restriction to the span of the basis |
| `candidate_not_locally_bounded` | the operators `φ_k ↦ exp(t μ_k) φ_k` are not uniformly bounded on any interval `(0, t₀)` |
| `pairBasis_conditional`, `exists_both_inverses_fail` | an explicit conditional basis of `ℓ²(ℕ ⊕ ℕ)`, and the resulting operators |
| `partial_multiplier_bound` | `‖∑_{k<N} c_k α_k φ_k‖ ≤ 2√2 K N^γ ‖∑_{k<N} α_k φ_k‖` for `\|c_k\| ≤ 1`, with `γ = (1 + log₂(1 + √(1 - K⁻²)))/2 < 1` and `K` a bound for the partial sum projections |
| `partial_multiplier_bound_ratio` | the same with `ρ N^(log₂ ρ)`, `ρ = K + √(K² - 1)` |
| `single_basis_growth` | `‖exp(tB)‖ ≤ C (log log(t + e^e))^γ` for `B φ_k = ν_k⁻¹ φ_k`, `Re ν_k ≤ 0`, `\|ν_k\| ≥ exp(c 2^k)` |

Schauder bases are those of Mathlib (`SchauderBasis ℂ X`); they are not assumed to be normalised.
Unconditionality means unconditional convergence of all expansions. Generators are represented by
their graphs, that is by right derivatives of orbits at `0`.

## Scope

- `single_basis_growth` concerns one basis and eigenvalues of doubly exponential growth, and is not
  needed for Problem 1.3 of Lorist, Meyries and Veraar. Entry MF-17 of
  [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA) (A. Townsend, ed., revision
  `cad3785`) is recorded as Lean verified (30 September 2026) with the sharp exponent
  `(2/π) arccos(1/M)` of `log log t`; we have not re-run that verification.
- Zwart's theorem on groups with separated eigenvalues in a strip (J. Differential Equations 249
  (2010)) is not formalised; the exponents in Section 5 are those of Garrigós and Wojtaszczyk.

The definitions `IsC0Semigroup` and `generatorGraph`, the lemma `semigroup_eigenvector` and the mean
value step of `norm_exp_sub_exp_le` are taken from the author's library on separated constants for
the inverse generator problem, [10.5281/zenodo.25546726](https://doi.org/10.5281/zenodo.25546726)
(v1.0.0). The library imports neither `zoowirt/inverse-generator-lean` nor
`10.5281/zenodo.25236980`. Related Lean 4 developments in
[TauCeti](https://github.com/TauCetiProject/TauCeti) (revision `a6aa384`, 22 December 2026) cover
strongly continuous semigroups (`Analysis/Semigroups/`), Schauder and unconditional bases
(`Analysis/Normed/Module/Bases/`), and Kato's oblique projection identity
(`Analysis/InnerProductSpace/ObliqueProjection.lean`).

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` prints the axioms of all 141 public declarations; only `propext`,
`Classical.choice` and `Quot.sound` occur. The same 141 names are annotated in the paper and found in
the compiled environment:

```bash
lake env lean scripts/EnvironmentInventory.lean > env.txt
python3 scripts/declaration_inventory.py --env env.txt
```

`scripts/verify_dual_inverse_generator_and_gurarii_james.py` (NumPy) tests the estimates numerically on
finite samples and writes the accompanying JSON report.

## License

Apache-2.0
