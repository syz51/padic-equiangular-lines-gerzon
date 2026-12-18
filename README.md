# A Three-Regime Trichotomy for $p$-Adic Equiangular Lines and a Universal Harmonic Gerzon Bound

[![Verification](https://github.com/syz51/padic-equiangular-lines-gerzon/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/padic-equiangular-lines-gerzon/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24754215.svg)](https://doi.org/10.5281/zenodo.24754215)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.03119-0969da.svg)](https://hexagonmath.org/2612.03119)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/padic-equiangular-lines-gerzon.pdf)** · **Hexagon:** [hexagon:2612.03119](https://hexagonmath.org/2612.03119) · [Zenodo Preprint (Concept DOI)](https://doi.org/10.5281/zenodo.24754215) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, all Lean files original beyond standard Mathlib, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite.

## Main results

Equip $`\mathbb{Q}_p^d`$ with the standard symmetric inner product $`\langle x, y \rangle := \sum_{r=1}^d x_r y_r`$. Call $`\{\tau_j\}_{j=1}^n \subset \mathbb{Q}_p^d`$ **unrestricted $p$-adic $\gamma$-equiangular lines** if $`\langle \tau_j, \tau_j \rangle = 1`$ for all $j$ and $`\lvert \langle \tau_j, \tau_k \rangle \rvert_p = \gamma`$ for all $j \neq k$ (dropping the auxiliary frame-operator diagonalizability and $p$-adic Cauchy–Schwarz Condition (iii) of K. M. Krishna, *Bull. Polish Acad. Sci. Math.* **72** (2024), 103–110 / `arXiv:2408.00810v3`, Def. 2.3).

We settle the two problems left open by Krishna — dropping Condition (iii) of Definition 2.3 and deriving a universal $p$-adic Gerzon bound without Theorem 2.12's constant-square hypothesis — by showing that ultrametricity splits $\gamma$ into **three incompatible regimes** for every prime $p \ge 2$ and every dimension $d \ge 1$:

### 1. Regime I ($\gamma < 1$ — Sharp Dimension Cap)

The Gram matrix reduces to $`I_n \pmod p`$, forcing linear independence and **$n \le d$** (Theorem 2.1). Sharpness $n = d$ holds at $\gamma = 0$ (standard basis) and, via a universal two-parameter Hensel equicorrelated family $`\tau_i = a e_i + b \mathbf{1}`$, at every $`\gamma = p^{-m}`$ ($m \ge 1$ for odd $p$; $m \ge 3$ for $p = 2$) in every dimension $d \ge 1$ (Proposition 2.2).

### 2. Regime II ($\gamma = 1$ — Uncountable Continuum & Full Def.-2.3 Refutation)

No finite upper bound exists in $`\mathbb{Q}_p^d`$ for $d \ge 2$. The explicit algebraic circle map

$$
\tau(t) = \left(\frac{1 - (pt)^2}{1 + (pt)^2}, \frac{2pt}{1 + (pt)^2}\right) \qquad (t \in \mathbb{Z}_p)
$$

embeds $`\mathbb{Z}_p`$ injectively into pairwise distinct $\gamma = 1$ lines in $`\mathbb{Q}_p^2`$ for every prime $p \ge 2$ (Theorem 3.2, giving continuum cardinality $`\lvert \mathbb{Z}_p \rvert = \mathfrak{c}`$). Even restoring **all** of Krishna's Definition 2.3 (including literal diagonalizability of $`S_\tau`$ over $`\mathbb{Q}_p`$ and the $p$-adic Cauchy–Schwarz inequality), arbitrarily large finite sets exist in $`\mathbb{Q}_p^2`$ for every odd prime $p \ge 3$ and $p \nmid n$, in $`\mathbb{Q}_2^3`$ for every odd $n \ge 1$, and in $`\mathbb{Q}_2^2`$ for every $n \ge 1$ with $64 \mid n$ (Theorem 3.3) — complementing the $2$-adic parity obstruction for odd $n$ obtained by specializing Krishna's Theorem 2.4 (Proposition 3.1).

### 3. Regime III ($`\gamma = p^m > 1`$ — PID Lattice Reduction, Blokhuis–Moorhouse Extension & Low-Dimensional Classification)

Our main mechanism is a $`\mathbb{Z}_p`$-PID lattice reduction on $`L = \sum_{j=1}^n \mathbb{Z}_p \tau_j`$ (free of rank $r \le d$) descending $`p^m \langle \cdot, \cdot \rangle`$ to a possibly degenerate symmetric bilinear form $B$ on $`\mathbb{F}_p^r`$ with $n$ isotropic pairwise non-orthogonal images, coupled with a degenerate-form extension and modulo $p$ sharpening of the finite-geometry polynomial bound of A. Blokhuis and G. E. Moorhouse (*J. Algebraic Combin.* **4** (1995), 295–316, Theorem 1.3; Proposition 4.1). Writing $`D_{d,2} = d`$ (degree $1$ linear polynomials, with no quadratic quotient) and $`D_{d,p} = \binom{d + p - 2}{p - 1} - \binom{d + p - 4}{p - 3}`$ for odd $p \ge 3$, this yields the unconditional refined modulo $p$ bound (Theorem 4.2):

$$
n \le D_{d,p} + 1 \quad (\text{if } p \mid D_{d,p}), \qquad n \le D_{d,p} \quad (\text{if } p \nmid D_{d,p}).
$$

In particular, $n \le d + 1$ ($n \le d$ for odd $d$) at $p = 2$, and the **classical Gerzon bound $`n \le \frac{d(d+1)}{2}`$ holds unconditionally at $p = 3$** for all $d \ge 1$ without Condition (iii) or constant off-diagonal squares. In low dimensions, we obtain exact classifications for every odd prime $p$:

- **$d = 2$ (Theorem 5.1):** $n \le 1$ when $`p \equiv 3 \pmod 4`$ (Regime III is empty); $`n_{\max} = 2`$ when $`p \equiv 1 \pmod 4`$.
- **$d = 3$ (Theorem 5.3):** Exact maximum **$`n_{\max}(\mathbb{Q}_p^3, \gamma > 1) = p + 1`$** for every odd prime $p$, combining PID lattice reduction with the classical projective conic count $`\lvert \mathcal{C}(\mathbb{F}_p) \rvert = p + 1`$ (Proposition 5.2, Table B) and a universal stereographic Hensel lift at $`\gamma = p^{2k}`$. For **every prime $p \ge 7$**, this yields $`n = p + 1 \ge 8 > \frac{3 \cdot 4}{2} = 6`$, strictly exceeding the classical Gerzon bound in Regime III. Explicit Hensel witnesses in $`\mathbb{Q}_3^3`$ ($n = 4, \gamma = 9$) and $`\mathbb{Q}_5^3`$ ($n = 6, \gamma = 25$) already beat $n \le d$ while having non-constant $`\langle \tau_i, \tau_j \rangle^2`$ (Proposition 5.4).

## Repository layout

- [`paper/padic-equiangular-lines-gerzon.pdf`](paper/padic-equiangular-lines-gerzon.pdf) — compiled manuscript PDF (built from pure-ASCII [`paper/padic-equiangular-lines-gerzon.tex`](paper/padic-equiangular-lines-gerzon.tex) and [`paper/references.bib`](paper/references.bib)).
- [`lean/README.md`](lean/README.md) — plain-prose guide to the Lean 4 formalization and multi-kernel verification.
- [`lean/INDEX.md`](lean/INDEX.md) — strict two-table map from manuscript theorem numbers to Lean declarations (**Table A:** 14 original comparator-checked theorems; **Table B:** 2 known/classical prerequisites formalized for completeness).
- [`lean/DEPARTURES.md`](lean/DEPARTURES.md) — transparent Bucket A / Bucket B (`Bucket B = 0`) audit of formalization conventions vs. printed prose.
- [`lean/Headline.lean`](lean/Headline.lean) — five-minute referee showcase stating the four headline results and a concrete $p = 7, d = 3, n = 8$ witness directly in raw Mathlib sum notation.
- [`lean/Statement.lean`](lean/Statement.lean) — concise, proof-free specification of all 14 original Table A theorem statements, paired with [`lean/comparator.json`](lean/comparator.json) (`"enable_nanoda": true`).
- [`lean/PadicEquiangular/`](lean/PadicEquiangular/) — `Defs.lean`, `RegimeI.lean`, `RegimeII.lean`, `HarmonicModP.lean`, `RegimeIII.lean`, and `VerifyAxioms.lean` (all original Lean 4 modules beyond standard Mathlib).
- [`lean/Solution.lean`](lean/Solution.lean) — top-level zero-`sorry` export checked against `Statement.lean` by all five kernels.
- [`REFERENCES.md`](REFERENCES.md) — primary-source verification ledger and 3-channel prior-art audit log.
- [`scripts/verify_flint.py`](scripts/verify_flint.py) — independent 60-digit FLINT/Arb and exact SymPy cross-checks.
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) & [`.github/workflows/verify-paper-flint.yml`](.github/workflows/verify-paper-flint.yml) — path-filtered CI running five independent Lean kernels across three languages (`lake comparator` C++ + Rust `nanoda_bin`, Rust `con-ron --verified`, Lean `con-leche --verified`, `lake build --wfail` + `leanchecker` + `leanchecker-paranoid` + Lean `lean4lean --fresh`) and FLINT/SymPy + Tectonic PDF verification.

## Epistemic closure: 100% formalized in Lean 4

Every numbered theorem and proposition in the paper (14 original Table A declarations in `lean/comparator.json` plus 2 known/classical Table B prerequisites in `lean/Solution.lean`) is proved end-to-end in Lean 4 directly from standard Mathlib definitions (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only), and zero unformalized analytic prose proofs.

## Verification

### Lean 4 (5-kernel, 3-language check)

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker PadicEquiangular.Defs PadicEquiangular.RegimeI PadicEquiangular.RegimeII PadicEquiangular.HarmonicModP PadicEquiangular.RegimeIII Solution Headline
lake env lean PadicEquiangular/VerifyAxioms.lean
```

Full 5-kernel, 3-language verification (`lake comparator` inside `bwrap` with C++ kernel + Rust `nanoda_bin`, Rust `con-ron --verified`, Lean `con-leche --verified`, `leanchecker`/`leanchecker-paranoid`, and Lean `lean4lean --fresh`) runs automatically on Lean changes in [`.github/workflows/verify.yml`](.github/workflows/verify.yml) with zero custom scripts in CI's Trusted Computing Base.

### 60-digit FLINT and SymPy cross-checks

```bash
cd scripts
uv run python verify_flint.py
```

### Compiling the manuscript

```bash
cd paper
tectonic -X compile padic-equiangular-lines-gerzon.tex
```

## Acknowledgments and transparency disclosure

I am an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity), and I take sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. I did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages (`lake comparator` C++, `nanoda_bin` Rust, `con-ron` Rust, `con-leche` Lean, and `lean4lean` Lean), whose exact theorem statements can be audited directly in [`lean/Headline.lean`](lean/Headline.lean) and [`lean/Statement.lean`](lean/Statement.lean).

## License and citation

- Code, Lean 4 formalization, and verification scripts: **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC-BY-4.0** ([`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
