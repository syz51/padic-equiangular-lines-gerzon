# The Lean 4 Formalization and the Paper

This directory contains a complete, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.33.1`, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`) of *A Three-Regime Trichotomy for p-Adic Equiangular Lines and a Universal Harmonic Gerzon Bound* (`../paper/padic-equiangular-lines-gerzon.pdf`).

**Epistemic closure status (100% end-to-end formalized):** Every single numbered theorem, proposition, lemma, and corollary in the manuscript — all 16 numbered results formalized as 24 declarations in `comparator.json` plus 4 wrapper-free elementary corollaries in `Headline.lean` — is proved end-to-end in Lean 4 directly from standard Mathlib types (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with **zero `sorry`**, **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only), and **zero unformalized analytic prose proofs**.

## File layout

- [`PadicEquiangular/Defs.lean`](PadicEquiangular/Defs.lean) — the nine minimal core definitions (`padicDot`, `IsUnrestrictedEquiangular`, `frameMatrix`, `SatisfiesKrishnaCondIII`, `IsKrishnaEquiangular`, `rationalCircle`, `matJSubI`, `harmonicDim`, `sharpModPBound`), containing zero proofs.
- [`Statement.lean`](Statement.lean) — concise, proof-free specification of all 24 formalized theorem statements, paired with [`comparator.json`](comparator.json) (`"challenge_module": "Statement"`, `"solution_module": "Solution"`, `"enable_nanoda": true`). Intentionally excluded from `defaultTargets` so `lake build --wfail` checks only zero-`sorry` proof libraries.
- [`PadicEquiangular/RegimeI.lean`](PadicEquiangular/RegimeI.lean) — Regime I ($\gamma < 1$) linear independence and sharp dimension cap $n \le d$, orthonormal sharpness ($\gamma = 0$), and universal Hensel equicorrelated sharpness ($\gamma = p^{-m}$ for every prime $p$ and dimension $d \ge 1$), plus concrete witnesses.
- [`PadicEquiangular/RegimeII.lean`](PadicEquiangular/RegimeII.lean) — self-contained proof of Krishna's relative bound (2024, Thm. 2.4) and the $p = 2, d = 2$ parity obstruction for odd $n$, uncountable $`\mathbb{Z}_p`$ continuum in $`\mathbb{Q}_p^2`$ (all primes $p \ge 2$), and full Krishna Def.-2.3 compliance in $`\mathbb{Q}_p^2`$ (odd $p, p \nmid n$), $`\mathbb{Q}_2^3`$ (odd $n$), and $`\mathbb{Q}_2^2`$ ($64 \mid n$), plus concrete witnesses.
- [`PadicEquiangular/HarmonicModP.lean`](PadicEquiangular/HarmonicModP.lean) — exact $`\mathbb{F}_p`$ rank of $`J_n - I_n`$, dimension of homogeneous polynomials over a field, sharp and uniform modulo $p$ isotropic harmonic polynomial quotient bounds, and the elementary $r \le 3$ conic cap $n \le p + 1$.
- [`PadicEquiangular/RegimeIII.lean`](PadicEquiangular/RegimeIII.lean) — PID lattice reduction over $`\mathbb{Z}_p`$, universal and sharp modulo $p$ harmonic Hadamard-power Gerzon bounds, unconditional classical Gerzon bound $`n \le \frac{d(d+1)}{2}`$ at $p = 3$, complete $d = 2$ classification, exact $d = 3$ maximum $`n_{\max}(\mathbb{Q}_p^3, \gamma > 1) = p + 1`$ for every odd prime $p$, and explicit Hensel witnesses in $`\mathbb{Q}_3^3`$ ($n = 4$) and $`\mathbb{Q}_5^3`$ ($n = 6$) bypassing Krishna Thm. 2.12.
- [`Headline.lean`](Headline.lean) — five-minute referee showcase restating the four headline results directly in raw Mathlib sum notation (`∑ r, τ i r * τ j r`) with zero custom wrappers.
- [`Solution.lean`](Solution.lean) and [`PadicEquiangular.lean`](PadicEquiangular.lean) — zero-`sorry` top-level exports.
- [`PadicEquiangular/VerifyAxioms.lean`](PadicEquiangular/VerifyAxioms.lean) — `#print axioms` audit target.
- [`INDEX.md`](INDEX.md) — 1-to-1 map from manuscript theorem numbers to Lean declarations.
- [`DEPARTURES.md`](DEPARTURES.md) — transparent audit of every formalization convention vs. printed prose.

## Independent 5-kernel, 3-language verification

Every push runs [`.github/workflows/verify.yml`](../.github/workflows/verify.yml) with zero custom scripts in CI's Trusted Computing Base:

1. **Kernel 1 (C++):** Official Lean kernel replay inside `leanprover/comparator` (`landrun`-sandboxed clean runner) + `lake build --wfail` + `lake env leanchecker`.
2. **Kernel 2 (Rust):** `ammkrn/nanoda_lib` (`nanoda_bin`, commit `90b9055e25`).
3. **Kernel 3 (Rust):** `leanprover/con-ron` (Aeneas-verified Rust port of `con-leche`, commit `88739d4e24`).
4. **Kernel 4 (Lean):** `leanprover/con-leche` (formally verified consistent Lean checker, commit `ac26ce1b18`).
5. **Kernel 5 (Lean):** `digama0/lean4lean` (pure-Lean kernel `--fresh` full transitive closure replay, commit `8a3735aa0b`).

## Local check

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker PadicEquiangular.Defs PadicEquiangular.RegimeI PadicEquiangular.RegimeII PadicEquiangular.HarmonicModP PadicEquiangular.RegimeIII Solution Headline
lake env lean PadicEquiangular/VerifyAxioms.lean
```
