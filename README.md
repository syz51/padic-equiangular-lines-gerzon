# A Three-Regime Trichotomy for $p$-Adic Equiangular Lines and a Universal Harmonic Gerzon Bound

[![Verification](https://github.com/syz51/padic-equiangular-lines-gerzon/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/padic-equiangular-lines-gerzon/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24754215.svg)](https://doi.org/10.5281/zenodo.24754215)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**Paper (PDF):** [**`paper/padic-equiangular-lines-gerzon.pdf`**](paper/padic-equiangular-lines-gerzon.pdf) (11 pages, `amsart`) · **Zenodo Preprint (`v1.0.0`):** [`10.5281/zenodo.24754216`](https://doi.org/10.5281/zenodo.24754216) · **5-Minute Lean Audit:** [`lean/Headline.lean`](lean/Headline.lean) · [`lean/Statement.lean`](lean/Statement.lean)

This repository contains the [compiled manuscript PDF](paper/padic-equiangular-lines-gerzon.pdf), LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.33.1`, with Mathlib, verified across five independent Lean kernels in three languages), and 60-digit FLINT / SymPy verification suite for:

> **Yizhe Sun** ([ORCID](https://orcid.org/0009-0005-6505-5461)), *A Three-Regime Trichotomy for p-Adic Equiangular Lines and a Universal Harmonic Gerzon Bound* (2026). ([PDF](paper/padic-equiangular-lines-gerzon.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24754216))

## Main results

Equip $`\mathbb{Q}_p^d`$ with the standard symmetric inner product $`\langle x, y \rangle := \sum_{r=1}^d x_r y_r`$. Call $`\{\tau_j\}_{j=1}^n \subset \mathbb{Q}_p^d`$ **unrestricted $p$-adic $\gamma$-equiangular lines** if $`\langle \tau_j, \tau_j \rangle = 1`$ for all $j$ and $`\lvert \langle \tau_j, \tau_k \rangle \rvert_p = \gamma`$ for all $j \neq k$ (dropping the auxiliary frame-operator diagonalizability and $p$-adic Cauchy–Schwarz Condition (iii) of K. M. Krishna, *Bull. Polish Acad. Sci. Math.* **72** (2024), 103–110 / `arXiv:2408.00810v3`, Def. 2.3).

We resolve both open problems posed by Krishna — characterizing $p$-adic $\gamma$-equiangular lines without Condition (iii) and establishing a universal $p$-adic Gerzon bound without constant off-diagonal squares — by showing that ultrametricity splits $\gamma$ into **three incompatible regimes** for every prime $p \ge 2$ and every dimension $d \ge 1$:

### 1. Regime I ($\gamma < 1$ — Sharp Dimension Cap)

The Gram matrix reduces to $`I_n \pmod p`$, forcing linear independence and **$n \le d$** (Theorem 2.1). Sharpness $n = d$ holds at $\gamma = 0$ and, via a two-parameter Hensel equicorrelated family $`\tau_i = a e_i + b \mathbf{1}`$, at every $`\gamma = p^{-m}`$ ($m \ge 1$ for odd $p$; $m \ge 3$ for $p = 2$) in every dimension $d \ge 1$ (Proposition 2.2).

### 2. Regime II ($\gamma = 1$ — Uncountable Continuum & Full Def.-2.3 Refutation)

No finite upper bound exists in $`\mathbb{Q}_p^d`$ for $d \ge 2$. The explicit algebraic circle map

$$
\tau(t) = \left(\frac{1 - (pt)^2}{1 + (pt)^2}, \frac{2pt}{1 + (pt)^2}\right) \qquad (t \in \mathbb{Z}_p)
$$

embeds $`\mathbb{Z}_p`$ injectively into pairwise distinct $\gamma = 1$ lines in $`\mathbb{Q}_p^2`$ for every prime $p \ge 2$, producing $`\lvert \mathbb{Z}_p \rvert = \mathfrak{c}`$ lines (Theorem 3.3). Even restoring **all** of Krishna's Definition 2.3 (including literal diagonalizability of $`S_\tau`$ over $`\mathbb{Q}_p`$ and the $p$-adic Cauchy–Schwarz inequality), arbitrarily large finite sets exist in $`\mathbb{Q}_p^2`$ for every odd prime $p \ge 3$ and $p \nmid n$, in $`\mathbb{Q}_2^3`$ for every odd $n \ge 1$, and in $`\mathbb{Q}_2^2`$ for every $n \ge 1$ with $64 \mid n$ (Theorem 3.4) — complementing Krishna's parity obstruction forbidding odd $n$ in $`\mathbb{Q}_2^2`$ (Corollary 3.2).

### 3. Regime III ($`\gamma = p^m > 1`$ — Universal Harmonic Hadamard-Power Gerzon Bound & Low-Dimensional Classification)

PID lattice reduction on $`L = \sum_{j=1}^n \mathbb{Z}_p \tau_j`$ (free of rank $r \le d$) descends $`p^m \langle \cdot, \cdot \rangle`$ to a symmetric bilinear form $B$ on $`\mathbb{F}_p^r`$ with $n$ isotropic pairwise non-orthogonal images, whose $(p-1)$-th Hadamard power is $`J_n - I_n`$. Factoring evaluation through the harmonic polynomial quotient $`\mathbb{F}_p[x_1, \dots, x_r]_{p-1} / (q_B \cdot \mathbb{F}_p[x_1, \dots, x_r]_{p-3})`$ of dimension $`D_{r,p} = \binom{r + p - 2}{p - 1} - \binom{r + p - 4}{p - 3}`$ ($`D_{r,2} = r`$) yields the unconditional sharp modulo $p$ bound (Theorem 4.5):

$$
n \le D_{d,p} + 1 \quad (\text{if } p \mid D_{d,p}), \qquad n \le D_{d,p} \quad (\text{if } p \nmid D_{d,p}).
$$

In particular, $n \le d + 1$ ($n \le d$ for odd $d$) at $p = 2$, and the **classical Gerzon bound $`n \le \frac{d(d+1)}{2}`$ holds unconditionally at $p = 3$** for all $d \ge 1$ without Condition (iii) or Krishna Theorem 2.12's constant-square hypothesis (Corollary 4.6). In low dimensions, we obtain exact classifications for every odd prime $p$:

- **$d = 2$ (Theorem 5.1):** $n \le 1$ when $`p \equiv 3 \pmod 4`$ (Regime III is empty); $`n_{\max} = 2`$ when $`p \equiv 1 \pmod 4`$.
- **$d = 3$ (Theorem 5.3):** Exact maximum **$`n_{\max}(\mathbb{Q}_p^3, \gamma > 1) = p + 1`$** for every odd prime $p$, proved by an elementary hyperbolic-plane conic cap and a universal stereographic Hensel lift at $`\gamma = p^{2k}`$. Explicit Hensel witnesses in $`\mathbb{Q}_3^3`$ ($n = 4, \gamma = 9$) and $`\mathbb{Q}_5^3`$ ($n = 6, \gamma = 25$) beat the Regime-I cap $n \le d$ while having non-constant $`\langle \tau_i, \tau_j \rangle^2`$ (Proposition 5.4).

## Repository layout

- [`paper/padic-equiangular-lines-gerzon.pdf`](paper/padic-equiangular-lines-gerzon.pdf) — compiled manuscript PDF (also built from [`paper/padic-equiangular-lines-gerzon.tex`](paper/padic-equiangular-lines-gerzon.tex) and [`paper/references.bib`](paper/references.bib) in CI).
- [`lean/README.md`](lean/README.md) — plain-prose guide to the Lean 4 formalization and multi-kernel verification.
- [`lean/INDEX.md`](lean/INDEX.md) — 1-to-1 map from manuscript theorem numbers to Lean declarations.
- [`lean/DEPARTURES.md`](lean/DEPARTURES.md) — transparent audit of formalization conventions vs. printed prose.
- [`lean/Headline.lean`](lean/Headline.lean) — five-minute referee showcase stating the four headline results directly in raw Mathlib sum notation.
- [`lean/Statement.lean`](lean/Statement.lean) — concise, proof-free specification of all 24 formalized theorem statements, paired with [`lean/comparator.json`](lean/comparator.json) (`"enable_nanoda": true`).
- [`lean/PadicEquiangular/`](lean/PadicEquiangular/) — `Defs.lean`, `RegimeI.lean`, `RegimeII.lean`, `HarmonicModP.lean`, `RegimeIII.lean`, and `VerifyAxioms.lean`.
- [`lean/Solution.lean`](lean/Solution.lean) — top-level zero-`sorry` export checked against `Statement.lean` by all five kernels.
- [`REFERENCES.md`](REFERENCES.md) — primary-source verification ledger and 3-channel prior-art audit log.
- [`scripts/verify_flint.py`](scripts/verify_flint.py) — independent 60-digit FLINT/Arb and exact SymPy cross-checks.
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — CI running five independent Lean kernels across three languages (C++ `comparator` + `leanchecker`, Rust `nanoda_bin`, Rust `con-ron`, Lean `con-leche`, Lean `lean4lean`), FLINT/SymPy checks, and Tectonic PDF compilation.

## Epistemic closure: 100% formalized in Lean 4

Every numbered theorem, proposition, lemma, and corollary in the paper is proved end-to-end in Lean 4 directly from standard Mathlib definitions (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only), and zero unformalized analytic prose proofs.

## Verification

### Lean 4 (5-kernel, 3-language check)

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker PadicEquiangular.Defs PadicEquiangular.RegimeI PadicEquiangular.RegimeII PadicEquiangular.HarmonicModP PadicEquiangular.RegimeIII Solution Headline
lake env lean PadicEquiangular/VerifyAxioms.lean
```

Full 5-kernel, 3-language verification (`comparator` in `landrun`, Rust `nanoda_bin`, Rust `con-ron`, Lean `con-leche`, and Lean `lean4lean`) runs automatically on every push in [`.github/workflows/verify.yml`](.github/workflows/verify.yml) with zero custom scripts in CI's Trusted Computing Base.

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

## AI-assisted research and verification disclosure

The human author (Yizhe Sun) designed and engineered the research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The human author did not independently hand-verify every proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered theorem directly from standard Mathlib definitions across five independent Lean kernels in three languages (`comparator` C++, `nanoda_bin` Rust, `con-ron` Rust, `con-leche` Lean, and `lean4lean` Lean), whose exact theorem statements can be audited directly in [`lean/PadicEquiangular/Defs.lean`](lean/PadicEquiangular/Defs.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/Headline.lean`](lean/Headline.lean).

## License and citation

- Code, Lean 4 formalization, and verification scripts: **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC-BY-4.0** ([`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
