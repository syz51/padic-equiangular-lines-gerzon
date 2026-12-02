# 1-to-1 Manuscript-to-Lean Theorem Index (`lean/INDEX.md`)

Every numbered theorem, proposition, lemma, and corollary in [`../paper/padic-equiangular-lines-gerzon.pdf`](../paper/padic-equiangular-lines-gerzon.pdf) is formalized end-to-end in Lean 4 directly from standard Mathlib types (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`) with **zero `sorry`** and **zero unformalized analytic prose proofs**.

| Paper Reference | Description | Lean 4 Declaration (`PadicEquiangular.*`) | Source File | Comparator Checked |
| :--- | :--- | :--- | :--- | :---: |
| **Theorem 1.2(i) & Theorem 2.1** | Regime I ($\gamma < 1$) linear independence and sharp dimension cap $n \le d$ | `regime1_gram_mod_p_identity_forces_le_dim` | `PadicEquiangular/RegimeI.lean` | Yes |
| **Proposition 2.2(a)** | Regime I sharpness at $\gamma = 0$ ($n = d$) | `regime1_sharp_orthonormal` | `PadicEquiangular/RegimeI.lean` | Yes |
| **Proposition 2.2(b)** | Regime I universal Hensel sharpness at $\gamma = p^{-m}$ ($m \ge 1$ odd $p$, $m \ge 3$ for $p = 2$) | `regime1_sharp_positive_gamma` | `PadicEquiangular/RegimeI.lean` | Yes |
| **Proposition 3.1** | Self-contained proof of Krishna's $p$-adic van Lint–Seidel relative bound (2024, Thm. 2.4) | `krishna_van_lint_seidel_relative_bound` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Corollary 3.2** | Parity obstruction: no odd $n$ under Krishna Def. 2.3 in $`\mathbb{Q}_2^2`$ ($\gamma \le 1$) | `krishna_p2_d2_odd_impossible` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 1.2(ii) & Theorem 3.3** | Regime II ($\gamma = 1$) uncountable $`\mathbb{Z}_p`$ continuum in $`\mathbb{Q}_p^2`$ (all primes $p \ge 2$) | `regime2_rationalCircle_equiangular_continuum` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.4(a)** | Full Krishna Def.-2.3 refutation in $`\mathbb{Q}_p^2`$ (all odd $p \ge 3$, $p \nmid n$) | `regime2_def23_compliant_odd_prime` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.4(b)** | Full Krishna Def.-2.3 refutation in $`\mathbb{Q}_2^3`$ (all odd $n \ge 1$) | `regime2_def23_compliant_p2_dim3` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Theorem 3.4(c)** | Full Krishna Def.-2.3 refutation in minimal space $`\mathbb{Q}_2^2`$ (all $n \ge 1$ with $64 \mid n$) | `regime2_def23_compliant_p2_dim2` | `PadicEquiangular/RegimeII.lean` | Yes |
| **Lemma 4.1** | Exact $`\mathbb{F}_p`$ rank of $`J_n - I_n`$ | `rank_J_sub_I_zmod` | `PadicEquiangular/HarmonicModP.lean` | Yes |
| **Lemma 4.2** | Dimension $`\binom{r + k - 1}{k}`$ of homogeneous degree $k$ polynomials | `mvPolynomial_homogeneous_finrank` | `PadicEquiangular/HarmonicModP.lean` | Yes |
| **Proposition 4.3** | Sharp & uniform modulo $p$ isotropic harmonic polynomial quotient bounds | `harmonic_quotient_sharp_bound_zmod`, `harmonic_quotient_bound_zmod` | `PadicEquiangular/HarmonicModP.lean` | Yes |
| **Theorem 1.2(iii) & Theorem 4.5** | Regime III ($`\gamma = p^m > 1`$) sharp & uniform harmonic Hadamard-power Gerzon bounds | `regime3_sharp_mod_p_gerzon_bound`, `regime3_universal_padic_gerzon_bound` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Corollary 4.6** | Unconditional classical Gerzon bound $`n \le \frac{d(d+1)}{2}`$ at $p = 3$ | `regime3_gerzon_p_eq_3` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Theorem 5.1(a)–(c)** | Complete Regime-III classification in $`\mathbb{Q}_p^2`$ (odd $p$: $n \le 2$; $`p \equiv 3 \pmod 4 \Rightarrow n \le 1`$; $`p \equiv 1 \pmod 4 \Rightarrow n_{\max} = 2`$) | `regime3_dim2_odd_prime_bound`, `regime3_dim2_p_mod4_eq3_impossible`, `regime3_dim2_sharp_p_mod4_eq1` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Lemma 5.2 & Theorem 5.3** | Exact Regime-III maximum $`n_{\max}(\mathbb{Q}_p^3, \gamma > 1) = p + 1`$ for every odd prime $p$ | `conic_bound_dim3_zmod`, `regime3_dim3_odd_prime_bound`, `regime3_dim3_sharp_all_odd_primes` | `PadicEquiangular/HarmonicModP.lean`, `RegimeIII.lean` | Yes |
| **Proposition 5.4** | Explicit Hensel witnesses in $`\mathbb{Q}_3^3`$ ($n = 4, \gamma = 9$) and $`\mathbb{Q}_5^3`$ ($n = 6, \gamma = 25$) beating $n \le d$ and bypassing Krishna Thm. 2.12 | `regime3_witness_q3_d3_n4`, `regime3_witness_q5_d3_n6` | `PadicEquiangular/RegimeIII.lean` | Yes |
| **Headline Corollaries** | Four minimal-wrapper elementary corollaries stated purely with explicit `∑ r, τ i r * τ j r` sums | `elementary_regime1_cap`, `elementary_regime2_continuum`, `elementary_regime3_gerzon_p3`, `elementary_regime3_dim3_exact_max` | `Headline.lean` | Built (`--wfail` + `leanchecker`) |
