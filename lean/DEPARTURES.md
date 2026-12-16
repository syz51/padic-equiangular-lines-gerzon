# Paper-vs.-Lean Departures Audit (`lean/DEPARTURES.md`)

This document records every difference in notation, formulation, quantifiers, or auxiliary remarks between the printed manuscript (`paper/padic-equiangular-lines-gerzon.pdf`) and the machine-checked Lean 4 formalization (`lean/Statement.lean` and `lean/Solution.lean`).

**Summary:** **`Bucket B = 0` (zero mathematical gaps or avoidable weakenings).** Every numbered theorem and proposition in the manuscript — all 14 original Table A declarations in `lean/comparator.json`, all 2 known/classical Table B prerequisites in `lean/Solution.lean`, and all 4 wrapper-free elementary showcase corollaries in `lean/Headline.lean` — is proved end-to-end in Lean 4 (`v4.36.0` with Mathlib) directly from standard Mathlib types (`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `MvPolynomial`). All minor formalization conventions belong strictly to Bucket A below.

---

## Bucket A — Benign Formalization Conventions & Modeling Choices

### 1. Frame Operator Similarity Formulation (`SatisfiesKrishnaCondIII`)

- **Paper (Definition 1.1 / Krishna Def. 2.3(iii)):** States that the linear operator $`S_\tau(x) = \sum_{j=1}^n \langle x, \tau_j \rangle \tau_j`$ on $`\mathbb{Q}_p^d`$ is similar over $`\mathbb{Q}_p`$ to a diagonal operator with eigenvalues $`\lambda_1, \dots, \lambda_d \in \mathbb{Q}_p`$ satisfying $`\lvert \sum_{a=1}^d \lambda_a \rvert_p^2 \le \lvert d \rvert_p \lvert \sum_{a=1}^d \lambda_a^2 \rvert_p`$.
- **Lean (`PadicEquiangular/Defs.lean`):** Represents $`S_\tau`$ in the standard basis as `frameMatrix τ : Matrix (Fin d) (Fin d) ℚ_[p]` (`(a, b) ↦ ∑ j, τ j a * τ j b`) and states similarity as `IsUnit P.det ∧ P * frameMatrix τ = Matrix.diagonal lam * P`.
- **Equivalence:** Over the field $`\mathbb{Q}_p`$, `IsUnit P.det` is equivalent to invertibility of `P`, and right-multiplying by `P⁻¹` gives the exact conjugation `P * frameMatrix τ * P⁻¹ = Matrix.diagonal lam` (used directly inside the proof of `krishna_van_lint_seidel_relative_bound`).

### 2. Regime III Norm Quantifier ($\gamma > 1$ vs. $\gamma = p^m, m \ge 1$)

- **Paper:** States Regime III for $\gamma > 1$ in $`\mathbb{Q}_p^d`$, noting immediately that every nonzero value of the $p$-adic norm $`\lvert \cdot \rvert_p`$ on $`\mathbb{Q}_p`$ is an integer power of $p$, so any $\gamma > 1$ attained by $`\lvert \langle \tau_i, \tau_j \rangle \rvert_p`$ has the form $\gamma = p^m$ for a unique integer $m \ge 1$.
- **Lean (`RegimeIII.lean`):** Takes `m : ℕ` with `hm : 1 ≤ m` and `γ = (p : ℝ) ^ m` explicitly. If $\gamma > 1$ is not of the form $p^m$ ($m \ge 1$), no pair of vectors in $`\mathbb{Q}_p^d`$ can attain $`\lvert \langle \tau_i, \tau_j \rangle \rvert_p = \gamma`$, so $n \le 1$ vacuously.

### 3. Natural-Number Truncated Subtraction in `harmonicDim`

- **Paper:** Writes $`D_{d,p} = \binom{d + p - 2}{p - 1} - \binom{d + p - 4}{p - 3}`$ for odd $p \ge 3$ and $`D_{d,2} = d`$ at $p = 2$.
- **Lean (`Defs.lean`):** Defines `harmonicDim d p := if p = 2 then d else (d + p - 2).choose (p - 1) - (d + p - 4).choose (p - 3)`. For every odd prime $p \ge 3$ and $d \ge 1$, both arguments $d + p - 4 \ge 0$ and $p - 3 \ge 0$ are non-negative, and $`\binom{d + p - 4}{p - 3} \le \binom{d + p - 2}{p - 1}`$ holds without underflow (verified inside `harmonic_quotient_rank_le_zmod` and `harmonicDim_strictMono`). At $d = 1$ and odd $p \ge 3$, `d + p - 4 = p - 3` gives $`\binom{p - 1}{p - 1} - \binom{p - 3}{p - 3} = 1 - 1 = 0`$, and `sharpModPBound 1 p = 0 + 1 = 1`, matching the exact answer $n \le 1$.

### 4. Cardinality of the Regime-II Continuum

- **Paper (Theorem 3.2 and following prose):** Theorem 3.2 states the exact algebraic circle injection $`\tau : \mathbb{Z}_p \to \mathbb{Q}_p^2`$ up to sign ($`\tau(t) = \pm \tau(s) \implies t = s`$), with unit self-inner products and constant off-diagonal norm $1$. The surrounding prose notes that by the standard cardinality fact $`\lvert \mathbb{Z}_p \rvert = 2^{\aleph_0} = \mathfrak{c}`$, this yields a continuum of pairwise distinct lines.
- **Lean (`regime2_rationalCircle_equiangular_continuum`):** Proves the exact algebraic injection up to sign (`rationalCircle p t = rationalCircle p s ∨ rationalCircle p t = -rationalCircle p s → t = s`) for all `t, s : ℤ_[p]`, together with unit norm and constant off-diagonal norm `1`. The standard cardinality identity $`\lvert \mathbb{Z}_p \rvert = 2^{\aleph_0} = \mathfrak{c}`$ is not re-proved as a separate cardinal theorem.

### 5. Regime-II Minimal-Space Witness Parameterization at $p = 2$

- **Paper:** Remark 3.4 mentions that the numerical companion (`scripts/verify_flint.py`) also exhibits smaller $2$-adic witnesses such as $n = 32$ via Hensel-lifted $`(\sqrt{1 - (4 u_j)^2}, 4 u_j)`$, while Theorem 3.3(c) gives the clean all-rational closed-form infinite family $64 \mid n$ (`t_0 = 2`, `t_j = 4 j`) inside `rationalCircle 2`.
- **Lean (`regime2_def23_compliant_p2_dim2`):** Proves Theorem 3.3(c) for **every** $n \ge 1$ with $64 \mid n$ (and instantiates `n = 64` as Witness 2b). The $n = 32$ Hensel variant is only mentioned as a numerical remark and is not load-bearing for any theorem.

### 6. Regime-III `d = 3` Sharpness at Odd vs. Even Exponents $m$

- **Paper (Theorem 5.3 & Remark 5.5):** Proves $n \le p + 1$ for **every** $m \ge 1$ (both even and odd) and attains $n = p + 1$ at every **even** exponent $m = 2k \ge 2$ (`γ = p^(2k)`). Remark 5.5 notes that for odd $d$ and odd $m$, $`\det(p^m A^T A)`$ has odd $p$-adic valuation so the reduced form $B$ cannot be nondegenerate of full rank $r = d$; for odd primes $p$ at $d = 3$ and odd $m$, quotienting by $`\mathrm{rad}(B) \neq 0`$ forces $`n \le S_{2,p} = 2`$.
- **Lean:** Proves `regime3_dim3_odd_prime_bound` for ALL $m \ge 1$ and `regime3_dim3_sharp_all_odd_primes` for ALL even $m = 2k$ ($k \ge 1$). The refinement for odd exponent $m$ in Remark 5.5 is stated explicitly as a remark rather than a numbered theorem.

### 7. Existential Statement Packaging for Explicit Constructions (Propositions 2.2 and 5.4)

- **Paper:** Proposition 2.2 states the explicit two-parameter Hensel form $`\tau_i = a e_i + b \mathbf{1}`$ with $`a^2 = 1 - p^m`$ and $`d b^2 + 2ab = p^m`$; Proposition 5.4 states the explicit ordered vectors in $`\mathbb{Q}_3^3`$ ($n = 4$) and $`\mathbb{Q}_5^3`$ ($n = 6$) together with the exact unequal squares $`\frac{25}{81} \neq \frac{49}{81}`$ and $`\frac{529}{625} \neq \frac{576}{625}`$.
- **Lean (`Statement.lean`):** Exports these results cleanly as existential statements (`∃ τ, IsUnrestrictedEquiangular ...` and `∃ τ, IsUnrestrictedEquiangular ... ∧ (padicDot (τ 0) (τ 1)) ^ 2 ≠ (padicDot (τ 0) (τ 2)) ^ 2`) so `Statement.lean` remains concise and avoids exposing Hensel-lift implementation helpers. Inside `PadicEquiangular/RegimeI.lean` and `PadicEquiangular/RegimeIII.lean`, the proofs instantiate the exact printed closed-form vectors and exact off-diagonal dot products ($-\frac{5}{9}, \frac{7}{9}$ and $-\frac{23}{25}, \frac{24}{25}$) verbatim.

---

## Bucket B — Unformalized Gaps or Avoidable Weakenings

**None (`Bucket B = 0`).**
