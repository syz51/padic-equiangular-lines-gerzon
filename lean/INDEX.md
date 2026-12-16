# 1-to-1 Manuscript-to-Lean Theorem Index (`lean/INDEX.md`)

Every numbered theorem and proposition in [`../paper/padic-equiangular-lines-gerzon.pdf`](../paper/padic-equiangular-lines-gerzon.pdf) is formalized end-to-end in Lean 4 (`v4.36.0` with Mathlib) directly from standard Mathlib types (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with **zero `sorry`** and **zero unformalized analytic prose proofs**.

To separate genuine new contributions from known/classical prerequisites formalized for completeness, declarations are split strictly into **Table A** and **Table B**.

## Table A — Original Main Results & Substantive Technical Propositions

All **14** original declarations below are exported in [`Statement.lean`](Statement.lean) and verified against [`Solution.lean`](Solution.lean) by [`comparator.json`](comparator.json) across all five independent kernels in three languages.

| Paper Reference | Description | Lean 4 Declaration (`PadicEquiangular.*`) | Source File | Comparator Checked |
| :--- | :--- | :--- | :--- | :---: |
| **Theorem 1.2(i) & Theorem 2.1** | Regime I ($\gamma < 1$) linear independence and sharp dimension cap $n \le d$ | `regime1_gram_mod_p_identity_forces_le_dim` | `PadicEquiangular/RegimeI.lean` | Yes |
| **Proposition 2.2** | Regime I universal Hensel positive-angle sharpness at $`\gamma = p^{-m}`$ ($m \ge 1$ odd $p$, $m \ge 3$ for $p = 2$) | `regime1_sharp_positive_gamma` | `PadicEquiangular/RegimeI.lean` | Yes |
| **Theorem 1.2(ii) & Theorem 3.2** | Regime II ($\gamma = 1$) algebraic circle injection from $`\mathbb{Z}_p`$ into $`\mathbb{Q}_p^2`$ (all primes $p \ge 2$) | `regime2_rationalCircle_equiangular_continuum` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.3(a)** | Full Krishna Def.-2.3 refutation in $`\mathbb{Q}_p^2`$ (all odd $p \ge 3$, $p \nmid n$) | `regime2_def23_compliant_odd_prime` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.3(b)** | Full Krishna Def.-2.3 refutation in $`\mathbb{Q}_2^3`$ (all odd $n \ge 1$) | `regime2_def23_compliant_p2_dim3` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.3(c)** | Full Krishna Def.-2.3 refutation in minimal space $`\mathbb{Q}_2^2`$ (all $n \ge 1$ with $64 \mid n$) | `regime2_def23_compliant_p2_dim2` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Proposition 4.1** | Degenerate-form extension and modulo $p$ sharpening of Blokhuis–Moorhouse (1995, Thm. 1.3) | `harmonic_quotient_sharp_bound_zmod` | `PadicEquiangular/HarmonicModP.lean` | Yes |
| **Theorem 1.2(iii) & Theorem 4.2** | Regime III ($`\gamma = p^m > 1`$) universal refined modulo $p$ harmonic Gerzon bound via $`\mathbb{Z}_p`$-PID lattice reduction (incl. $p = 2$ linear and $p = 3$ classical Gerzon specializations) | `regime3_sharp_mod_p_gerzon_bound` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Theorem 5.1(a)** | Regime III emptiness in $`\mathbb{Q}_p^2`$ when $`p \equiv 3 \pmod 4`$ ($n \le 1$) | `regime3_dim2_p_mod4_eq3_impossible` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Theorem 5.1(b)** | Regime III sharpness $n = 2$ in $`\mathbb{Q}_p^2`$ when $`p \equiv 1 \pmod 4`$ (matching $`n \le S_{2,p} = 2`$) | `regime3_dim2_sharp_p_mod4_eq1` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Theorem 5.3(a)** | Regime III sharp upper bound $n \le p + 1$ in $`\mathbb{Q}_p^3`$ for every odd prime $p$ and $m \ge 1$ | `regime3_dim3_odd_prime_bound` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Theorem 5.3(b)** | Regime III universal stereographic Hensel sharpness $n = p + 1$ in $`\mathbb{Q}_p^3`$ at $`\gamma = p^{2k}`$ (exceeding classical Gerzon $6$ for every $p \ge 7$) | `regime3_dim3_sharp_all_odd_primes` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Proposition 5.4(a)** | Explicit Hensel witness in $`\mathbb{Q}_3^3`$ ($n = 4, \gamma = 9$) beating $n \le d$ and bypassing Krishna Thm. 2.12 | `regime3_witness_q3_d3_n4` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Proposition 5.4(b)** | Explicit Hensel witness in $`\mathbb{Q}_5^3`$ ($n = 6, \gamma = 25$) beating $n \le d$ and bypassing Krishna Thm. 2.12 | `regime3_witness_q5_d3_n6` | `PadicEquiangular/RegimeIII.lean` | Yes |

### Headline Five-Minute Referee Showcase (`Headline.lean`)

Four minimal-wrapper elementary corollaries stated directly in raw Mathlib sum notation (`∑ r, τ i r * τ j r`) plus a concrete non-vacuous $p = 7, d = 3, n = 8 > 6$ witness are checked by `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`:

| Showcase Target | Description | Lean 4 Declaration (`PadicEquiangular.Headline.*`) | Source File |
| :--- | :--- | :--- | :--- |
| **Headline 1–4** | Raw-Mathlib-sum statements of Regime I cap, Regime II circle injection, $p = 3$ unconditional Gerzon bound, and $d = 3$ exact maximum $n = p + 1$ (plus concrete $p = 7, n = 8$ witness) | `elementary_regime1_cap`, `elementary_regime2_continuum`, `elementary_regime3_gerzon_p3`, `elementary_regime3_dim3_exact_max` | `Headline.lean` |

## Table B — Known / Classical Prerequisites Formalized from Mathlib for Completeness

The following **2** background results are formally proved inside [`Solution.lean`](Solution.lean) and verified by `lake build --wfail`, `leanchecker`, `leanchecker-paranoid`, and `lean4lean`, but are **deliberately excluded** from `Statement.lean` and `comparator.json` so headline counts reflect only original results (never counted as novel math):

| Paper Reference | Description | Lean 4 Declaration (`PadicEquiangular.*`) | Source File | Verification |
| :--- | :--- | :--- | :--- | :---: |
| **Proposition 3.1** | Known; Krishna (2024, Thm. 2.4) $p$-adic van Lint–Seidel relative bound, formalized for completeness | `krishna_van_lint_seidel_relative_bound` | `PadicEquiangular/RegimeII.lean` | `--wfail` + `leanchecker` + `lean4lean` |
| **Proposition 5.2** | Classical; projective conic count $`\lvert \mathcal{C}(\mathbb{F}_p) \rvert = p + 1`$ (self-contained proof allowing possibly degenerate $B$ and $1 \le r \le 3$), formalized for completeness | `conic_bound_dim3_zmod` | `PadicEquiangular/HarmonicModP.lean` | `--wfail` + `leanchecker` + `lean4lean` |
