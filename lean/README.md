# The Lean 4 Formalization and the Paper

This directory contains a complete, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`; all Lean modules in this directory are original beyond standard Mathlib) of *A Three-Regime Trichotomy for p-Adic Equiangular Lines and a Universal Harmonic Gerzon Bound* (`../paper/padic-equiangular-lines-gerzon.pdf`).

**Epistemic closure status (100% end-to-end formalized; `Bucket B = 0`):** Every numbered theorem and proposition in the manuscript — all **14** original Table A declarations in `comparator.json`, both known/classical Table B prerequisites (`krishna_van_lint_seidel_relative_bound` and `conic_bound_dim3_zmod`) in `Solution.lean`, and all 4 wrapper-free elementary corollaries in `Headline.lean` — is proved end-to-end in Lean 4 directly from standard Mathlib types (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with **zero `sorry`**, **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only), and **zero unformalized analytic prose proofs**.

## File layout

- [`PadicEquiangular/Defs.lean`](PadicEquiangular/Defs.lean) — the nine minimal core definitions (`padicDot`, `IsUnrestrictedEquiangular`, `frameMatrix`, `SatisfiesKrishnaCondIII`, `IsKrishnaEquiangular`, `rationalCircle`, `matJSubI`, `harmonicDim`, `sharpModPBound`), containing zero proofs.
- [`Statement.lean`](Statement.lean) — concise, proof-free specification of all 14 original Table A theorem statements, paired with [`comparator.json`](comparator.json) (`"challenge_module": "Statement"`, `"solution_module": "Solution"`, `"enable_nanoda": true`). Intentionally excluded from `defaultTargets` so `lake build --wfail` checks only zero-`sorry` proof libraries.
- [`PadicEquiangular/RegimeI.lean`](PadicEquiangular/RegimeI.lean) — Regime I ($\gamma < 1$) linear independence and sharp dimension cap $n \le d$, and universal Hensel equicorrelated sharpness ($`\gamma = p^{-m}`$ for every prime $p$ and dimension $d \ge 1$), plus concrete witnesses.
- [`PadicEquiangular/RegimeII.lean`](PadicEquiangular/RegimeII.lean) — Table B self-contained proof of Krishna's relative bound (2024, Thm. 2.4), algebraic circle injection from $`\mathbb{Z}_p`$ into $`\mathbb{Q}_p^2`$ (all primes $p \ge 2$), and full Krishna Def.-2.3 compliance in $`\mathbb{Q}_p^2`$ (odd $p, p \nmid n$), $`\mathbb{Q}_2^3`$ (odd $n$), and $`\mathbb{Q}_2^2`$ ($64 \mid n$), plus concrete witnesses.
- [`PadicEquiangular/HarmonicModP.lean`](PadicEquiangular/HarmonicModP.lean) — degenerate-form extension and modulo $p$ sharpening of Blokhuis–Moorhouse (1995, Thm. 1.3), plus Table B self-contained proof of the classical projective conic count $`\lvert \mathcal{C}(\mathbb{F}_p) \rvert = p + 1`$ (allowing possibly degenerate $B$ and $1 \le r \le 3$).
- [`PadicEquiangular/RegimeIII.lean`](PadicEquiangular/RegimeIII.lean) — $`\mathbb{Z}_p`$-PID lattice reduction, universal refined modulo $p$ harmonic Hadamard-power Gerzon bound (including $p = 2$ linear and $p = 3$ classical Gerzon specializations), complete $d = 2$ classification, exact $d = 3$ maximum $`n_{\max}(\mathbb{Q}_p^3, \gamma > 1) = p + 1`$ for every odd prime $p$ (exceeding classical Gerzon $6$ for every $p \ge 7$), and explicit Hensel witnesses in $`\mathbb{Q}_3^3`$ ($n = 4$) and $`\mathbb{Q}_5^3`$ ($n = 6$) bypassing Krishna Thm. 2.12.
- [`Headline.lean`](Headline.lean) — five-minute referee showcase restating the four headline results and a concrete $p = 7, d = 3, n = 8$ witness directly in raw Mathlib sum notation (`∑ r, τ i r * τ j r`) with zero custom wrappers.
- [`Solution.lean`](Solution.lean) and [`PadicEquiangular.lean`](PadicEquiangular.lean) — zero-`sorry` top-level exports.
- [`PadicEquiangular/VerifyAxioms.lean`](PadicEquiangular/VerifyAxioms.lean) — `#print axioms` audit target covering all Table A, Table B, and Headline declarations.
- [`INDEX.md`](INDEX.md) — strict two-table map (Table A original results vs. Table B known/classical prerequisites) from manuscript theorem numbers to Lean declarations.
- [`DEPARTURES.md`](DEPARTURES.md) — transparent Bucket A / Bucket B (`Bucket B = 0`) audit of formalization conventions vs. printed prose.

## Independent 5-kernel, 3-language verification

Every Lean change runs [`.github/workflows/verify.yml`](../.github/workflows/verify.yml) with zero custom scripts in CI's Trusted Computing Base:

1. **Kernel 1 (C++):** Official Lean `v4.36.0` kernel inside `bwrap`-sandboxed `lake comparator` + `lake build --wfail` + `leanchecker` + `leanchecker-paranoid`.
2. **Kernel 2 (Rust):** Bundled `ammkrn/nanoda_lib` (`nanoda_bin`) invoked inside `lake comparator`.
3. **Kernel 3 (Rust):** Bundled `leanprover/con-ron --verified` (Aeneas-verified Rust port of `con-leche`) replaying the SHA-256-verified NDJSON export.
4. **Kernel 4 (Lean):** Bundled `leanprover/con-leche --verified` (formally verified consistent Lean checker) on the same NDJSON export.
5. **Kernel 5 (Lean):** `digama0/lean4lean` (pure-Lean kernel `--fresh` full transitive closure replay, pinned commit `23fd0341e823a332ce5df21a1897c8afcbf34471`).

## Local check

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker PadicEquiangular.Defs PadicEquiangular.RegimeI PadicEquiangular.RegimeII PadicEquiangular.HarmonicModP PadicEquiangular.RegimeIII Solution Headline
lake env lean PadicEquiangular/VerifyAxioms.lean
```
