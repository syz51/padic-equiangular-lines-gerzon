import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic
import PadicEquiangular.Defs
import PadicEquiangular.RegimeI

/-!
# Regime II ($\gamma = 1$): Uncountable Continuum, Krishna's Relative Bound, and Full Def.-2.3 Refutations

Proves:
- `krishna_van_lint_seidel_relative_bound`: self-contained Lean proof of Krishna (2024, Thm. 2.4).
- `krishna_p2_d2_odd_impossible`: parity obstruction forbidding odd `n` in `ℚ_[2]^2` under Def. 2.3 (`γ ≤ 1`).
- `regime2_rationalCircle_equiangular_continuum`: uncountable `ℤ_[p]`-indexed continuum of
  distinct `γ = 1` lines in `ℚ_[p]^2` for every prime `p ≥ 2`.
- `regime2_def23_compliant_odd_prime`: full Krishna Def. 2.3 compliance in `ℚ_[p]^2` for every
  odd prime `p ≥ 3` and every `n` with `p ∤ n`.
- `regime2_def23_compliant_p2_dim3`: full Krishna Def. 2.3 compliance in `ℚ_[2]^3` for every odd `n`.
- `regime2_def23_compliant_p2_dim2`: full Krishna Def. 2.3 compliance in `ℚ_[2]^2` for every `n ≥ 1`
  with `64 ∣ n`.
-/

namespace PadicEquiangular

open scoped BigOperators

/-! ### Krishna's $p$-Adic van Lint–Seidel Relative Bound & Parity Obstruction -/

/-- **Krishna (2024, Theorem 2.4): $p$-Adic van Lint–Seidel Relative Bound.**
Any family satisfying Krishna's Definition 2.3 (including Condition (iii)) obeys
`‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2)`. -/
theorem krishna_van_lint_seidel_relative_bound
    {p d n : ℕ} [Fact p.Prime] {γ : ℝ}
    (τ : Fin n → Fin d → ℚ_[p])
    (hK : IsKrishnaEquiangular γ τ) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2) := by
  rcases hK with ⟨⟨hdiag, hoff⟩, ⟨P, lam, hPunit, hPsim, hCS⟩⟩
  have hPsim_inv : P * frameMatrix τ * P⁻¹ = Matrix.diagonal lam := by
    rw [hPsim, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPunit, Matrix.mul_one]
  have htr1 : Matrix.trace (frameMatrix τ) = ∑ a : Fin d, lam a := by
    have h1 : Matrix.trace (P * frameMatrix τ * P⁻¹) = Matrix.trace (frameMatrix τ) := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hPunit, Matrix.one_mul]
    rw [← h1, hPsim_inv, Matrix.trace_diagonal]
  have htr2 : Matrix.trace (frameMatrix τ * frameMatrix τ) = ∑ a : Fin d, (lam a) ^ 2 := by
    have hsq : P * (frameMatrix τ * frameMatrix τ) * P⁻¹ = Matrix.diagonal (fun a => (lam a) ^ 2) := by
      calc P * (frameMatrix τ * frameMatrix τ) * P⁻¹
          = (P * frameMatrix τ * P⁻¹) * (P * frameMatrix τ * P⁻¹) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hPunit, Matrix.one_mul]
        _ = Matrix.diagonal lam * Matrix.diagonal lam := by rw [hPsim_inv]
        _ = Matrix.diagonal (fun a => (lam a) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; ext a; ring
    have h1 : Matrix.trace (P * (frameMatrix τ * frameMatrix τ) * P⁻¹) =
        Matrix.trace (frameMatrix τ * frameMatrix τ) := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hPunit, Matrix.one_mul]
    rw [← h1, hsq, Matrix.trace_diagonal]
  have htr1_val : Matrix.trace (frameMatrix τ) = (n : ℚ_[p]) := by
    simp only [Matrix.trace, Matrix.diag, frameMatrix]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n, ∑ a : Fin d, τ j a * τ j a = 1 := fun j => hdiag j
    simp [hinner]
  have htr2_val : Matrix.trace (frameMatrix τ * frameMatrix τ) =
      ∑ i : Fin n, ∑ j : Fin n, (padicDot (τ i) (τ j)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frameMatrix, padicDot]
    calc ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin n, τ i a * τ i b) * (∑ j : Fin n, τ j b * τ j a)
        = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
            (τ i a * τ j a) * (τ i b * τ j b) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ i : Fin n, ∑ j : Fin n, (∑ a : Fin d, τ i a * τ j a) * (∑ b : Fin d, τ i b * τ j b) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul]
          conv_rhs =>
            arg 2; ext a
            rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin d, τ i r * τ j r) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  -- Split diagonal and off-diagonal terms in Tr(S^2).
  have htr2_split : Matrix.trace (frameMatrix τ * frameMatrix τ) =
      (n : ℚ_[p]) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (padicDot (τ i) (τ j)) ^ 2 := by
    rw [htr2_val]
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, (padicDot (τ i) (τ j)) ^ 2 =
        1 + ∑ j ∈ Finset.univ.erase i, (padicDot (τ i) (τ j)) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_pow]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hoff_norm : ‖∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (padicDot (τ i) (τ j)) ^ 2‖ ≤ γ ^ 2 := by
    have hsum_le : ∀ {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) {c : ℝ},
        0 ≤ c → (∀ x ∈ s, ‖f x‖ ≤ c) → ‖∑ x ∈ s, f x‖ ≤ c := by
      intro ι s f c hc hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hc
      | @insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (hf a (Finset.mem_insert_self a t)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))))
    refine hsum_le (Finset.univ : Finset (Fin n)) _ (sq_nonneg γ) (fun i _ => ?_)
    refine hsum_le (Finset.univ.erase i) _ (sq_nonneg γ) (fun j hj => ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [norm_pow, hoff i j hij]
  have htr2_norm : ‖∑ a : Fin d, (lam a) ^ 2‖ ≤ max ‖(n : ℚ_[p])‖ (γ ^ 2) := by
    rw [← htr2, htr2_split]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (le_max_left _ _) (hoff_norm.trans (le_max_right _ _)))
  rw [← htr1, htr1_val] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left htr2_norm (norm_nonneg _))

/-- **Parity Obstruction at `p = 2, d = 2`:**
Under Krishna's Definition 2.3, no odd number `n` of `γ`-equiangular lines (`γ ≤ 1`)
can exist in `ℚ_[2]^2`. -/
theorem krishna_p2_d2_odd_impossible {n : ℕ} {γ : ℝ} (hn : Odd n) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ¬ ∃ τ : Fin n → Fin 2 → ℚ_[2], IsKrishnaEquiangular γ τ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨τ, hK⟩
  have hbound := krishna_van_lint_seidel_relative_bound τ hK
  have hndvd : ¬ ((2 : ℤ) ∣ (n : ℤ)) := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hn_norm : ‖(n : ℚ_[2])‖ = 1 := by
    simpa using padic_norm_int_eq_one_of_not_dvd (p := 2) (n : ℤ) hndvd
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have hmax : max ‖(n : ℚ_[2])‖ (γ ^ 2) = 1 := by
    rw [hn_norm, max_eq_left]
    nlinarith
  simp only [Nat.cast_ofNat] at hbound
  rw [hmax, hn_norm, h2_norm] at hbound
  norm_num at hbound

/-! ### Explicit Algebraic Rational Circle Continuum (All Primes `p ≥ 2`) -/

lemma norm_p_mul_int_lt_one {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    ‖(p : ℚ_[p]) * (z : ℚ_[p])‖ < 1 := by
  rw [norm_mul, Padic.norm_p]
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hz : ‖(z : ℚ_[p])‖ ≤ 1 := z.2
  calc (p : ℝ)⁻¹ * ‖(z : ℚ_[p])‖
      ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
    _ < 1 := by linarith

/-- **Theorem 2a (Regime II `γ = 1` Uncountable Continuum in `ℚ_[p]^2`, All Primes `p ≥ 2`).**
The algebraic circle map `rationalCircle p : ℤ_[p] → ℚ_[p]^2` produces `|ℤ_[p]| = 𝔠`
pairwise distinct lines (no two proportional up to `±1`) with `⟨τ(t), τ(t)⟩ = 1` and
`‖⟨τ(t), τ(s)⟩‖ = 1` for all `t, s ∈ ℤ_[p]`. -/
theorem regime2_rationalCircle_equiangular_continuum (p : ℕ) [Fact p.Prime] :
    (∀ t : ℤ_[p], padicDot (rationalCircle p t) (rationalCircle p t) = 1) ∧
    (∀ t s : ℤ_[p], ‖padicDot (rationalCircle p t) (rationalCircle p s)‖ = 1) ∧
    (∀ t s : ℤ_[p], rationalCircle p t = rationalCircle p s ∨
      rationalCircle p t = -rationalCircle p s → t = s) := by
  have hden_norm : ∀ t : ℤ_[p], ‖(1 : ℚ_[p]) + ((p : ℚ_[p]) * t) ^ 2‖ = 1 := by
    intro t
    apply norm_one_add_lt_one
    rw [norm_pow]
    have hlt := norm_p_mul_int_lt_one t
    have hnn : 0 ≤ ‖(p : ℚ_[p]) * (t : ℚ_[p])‖ := norm_nonneg _
    nlinarith
  have hden_ne : ∀ t : ℤ_[p], (1 : ℚ_[p]) + ((p : ℚ_[p]) * t) ^ 2 ≠ 0 := by
    intro t h0
    have := hden_norm t
    rw [h0, norm_zero] at this
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold padicDot rationalCircle
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u : ℚ_[p] := (p : ℚ_[p]) * (t : ℚ_[p])
    have hd : (1 : ℚ_[p]) + u ^ 2 ≠ 0 := hden_ne t
    field_simp [hd]
    ring
  · intro t s
    unfold padicDot rationalCircle
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u : ℚ_[p] := (p : ℚ_[p]) * (t : ℚ_[p])
    set v : ℚ_[p] := (p : ℚ_[p]) * (s : ℚ_[p])
    have hdu : (1 : ℚ_[p]) + u ^ 2 ≠ 0 := hden_ne t
    have hdv : (1 : ℚ_[p]) + v ^ 2 ≠ 0 := hden_ne s
    have hcomb : (1 - u ^ 2) / (1 + u ^ 2) * ((1 - v ^ 2) / (1 + v ^ 2)) +
        2 * u / (1 + u ^ 2) * (2 * v / (1 + v ^ 2)) =
        (1 + (-u ^ 2 - v ^ 2 + u ^ 2 * v ^ 2 + 4 * u * v)) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      field_simp [hdu, hdv]
      ring
    rw [hcomb, norm_div, norm_mul, hden_norm t, hden_norm s, mul_one, div_one]
    apply norm_one_add_lt_one
    have hu : ‖u‖ < 1 := norm_p_mul_int_lt_one t
    have hv : ‖v‖ < 1 := norm_p_mul_int_lt_one s
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    have hterm1 : ‖-u ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith
    have hterm2 : ‖-v ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith
    have hterm3 : ‖u ^ 2 * v ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith
      have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith
      nlinarith
    have hterm4 : ‖4 * u * v‖ < 1 := by
      have h4 : ‖(4 : ℚ_[p])‖ ≤ 1 := by
        change ‖((4 : ℤ_[p]) : ℚ_[p])‖ ≤ 1
        exact PadicInt.norm_le_one 4
      rw [norm_mul, norm_mul]
      have huv_le : ‖u‖ * ‖v‖ < 1 := by nlinarith
      calc ‖(4 : ℚ_[p])‖ * ‖u‖ * ‖v‖
          ≤ 1 * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hu_nn) hv_nn
        _ < 1 := by linarith
    have h12 : ‖-u ^ 2 - v ^ 2‖ < 1 := by
      rw [sub_eq_add_neg]
      exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt hterm1 hterm2)
    have h123 : ‖-u ^ 2 - v ^ 2 + u ^ 2 * v ^ 2‖ < 1 :=
      lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h12 hterm3)
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h123 hterm4)
  · intro t s hts
    set u : ℚ_[p] := (p : ℚ_[p]) * (t : ℚ_[p])
    set v : ℚ_[p] := (p : ℚ_[p]) * (s : ℚ_[p])
    have hdu : (1 : ℚ_[p]) + u ^ 2 ≠ 0 := hden_ne t
    have hdv : (1 : ℚ_[p]) + v ^ 2 ≠ 0 := hden_ne s
    have hu : ‖u‖ < 1 := norm_p_mul_int_lt_one t
    have hv : ‖v‖ < 1 := norm_p_mul_int_lt_one s
    rcases hts with heq | hneg
    · have h1 := congrFun heq 1
      simp only [rationalCircle, Matrix.cons_val_one] at h1
      have hcross1 : 2 * u * (1 + v ^ 2) = 2 * v * (1 + u ^ 2) := (div_eq_div_iff hdu hdv).mp h1
      have hfac : 2 * (u - v) * (1 - u * v) = 0 := by linear_combination hcross1
      have h1uv_ne : (1 : ℚ_[p]) - u * v ≠ 0 := by
        intro hzero
        have hnorm : ‖(1 : ℚ_[p]) + (-(u * v))‖ = 1 := by
          apply norm_one_add_lt_one
          rw [norm_neg, norm_mul]
          have := norm_nonneg u; have := norm_nonneg v; nlinarith
        rw [← sub_eq_add_neg, hzero, norm_zero] at hnorm
        norm_num at hnorm
      have h2ne : (2 : ℚ_[p]) ≠ 0 := by norm_num
      have huv : u = v := by
        rcases mul_eq_zero.mp hfac with h2u | h1uv
        · rcases mul_eq_zero.mp h2u with h2 | hsub
          · exact absurd h2 h2ne
          · exact sub_eq_zero.mp hsub
        · exact absurd h1uv h1uv_ne
      have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hcoe : (t : ℚ_[p]) = (s : ℚ_[p]) := mul_left_cancel₀ hpne huv
      exact Subtype.ext hcoe
    · have h0 := congrFun hneg 0
      simp only [rationalCircle, Pi.neg_apply, Matrix.cons_val_zero] at h0
      have h0' : (1 - u ^ 2) / (1 + u ^ 2) = (-(1 - v ^ 2)) / (1 + v ^ 2) := by
        rw [neg_div]; exact h0
      have hcross : (1 - u ^ 2) * (1 + v ^ 2) = -(1 - v ^ 2) * (1 + u ^ 2) :=
        (div_eq_div_iff hdu hdv).mp h0'
      have hzero : (1 : ℚ_[p]) + (-(u ^ 2 * v ^ 2)) = 0 := by
        have h2ne : (2 : ℚ_[p]) ≠ 0 := by norm_num
        have h2 : 2 * ((1 : ℚ_[p]) + (-(u ^ 2 * v ^ 2))) = 0 := by linear_combination hcross
        exact (mul_eq_zero.mp h2).resolve_left h2ne
      have hnorm : ‖(1 : ℚ_[p]) + (-(u ^ 2 * v ^ 2))‖ = 1 := by
        apply norm_one_add_lt_one
        rw [norm_neg, norm_mul, norm_pow, norm_pow]
        have hu_nn := norm_nonneg u; have hv_nn := norm_nonneg v
        have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith
        have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith
        nlinarith
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm

/-! ### Explicit $2 \times 2$ Diagonalization Helper -/

/-- Any symmetric `2 × 2` matrix over a field `K` whose characteristic polynomial has
two distinct roots `ev₁ ≠ ev₂` in `K` is explicitly similar to `diag(ev₁, ev₂)`. -/
lemma symm2x2_similar_diag_of_vieta {K : Type*} [Field K]
    (A B C ev₁ ev₂ : K)
    (htr : ev₁ + ev₂ = A + C)
    (hdet : ev₁ * ev₂ = A * C - B ^ 2)
    (hne : ev₁ ≠ ev₂) :
    ∃ P : Matrix (Fin 2) (Fin 2) K,
      IsUnit P.det ∧
      P * (!![A, B; B, C] : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![ev₁, ev₂] * P := by
  by_cases hB : B = 0
  · subst hB
    have hprod : (ev₁ - A) * (ev₁ - C) = 0 := by linear_combination ev₁ * htr - hdet
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have hA : ev₁ = A := sub_eq_zero.mp h1
      have hC : ev₂ = C := by linear_combination htr - hA
      refine ⟨1, by simp, ?_⟩
      subst hA; subst hC
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hC : ev₁ = C := sub_eq_zero.mp h2
      have hA : ev₂ = A := by linear_combination htr - hC
      refine ⟨(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K), ?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp
      · subst hA; subst hC
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · let P : Matrix (Fin 2) (Fin 2) K := !![B, ev₁ - A; B, ev₂ - A]
    refine ⟨P, ?_, ?_⟩
    · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      have hdetP : P 0 0 * P 1 1 - P 0 1 * P 1 0 = B * (ev₂ - ev₁) := by
        dsimp only [P]; simp; ring
      rw [hdetP]
      exact mul_ne_zero hB (sub_ne_zero.mpr hne.symm)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
      · ring
      · linear_combination -ev₁ * htr + hdet
      · ring
      · linear_combination -ev₂ * htr + hdet

/-- Helper: `frameMatrix τ` for `τ : Fin n → Fin 2 → ℚ_[p]` equals `!![A, B; B, C]`. -/
lemma frameMatrix_dim2_eq {p n : ℕ} [Fact p.Prime] (τ : Fin n → Fin 2 → ℚ_[p]) :
    frameMatrix τ =
      !![∑ j : Fin n, τ j 0 * τ j 0, ∑ j : Fin n, τ j 0 * τ j 1;
         ∑ j : Fin n, τ j 0 * τ j 1, ∑ j : Fin n, τ j 1 * τ j 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [frameMatrix]
  refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-! ### Full Krishna Def.-2.3 Refutations (All Odd Primes `p ≥ 3`, `ℚ_[2]^3`, and `ℚ_[2]^2`) -/

/-- **Theorem 2b (Full Krishna Def.-2.3 Refutation for Odd Primes `p ≥ 3` in `ℚ_[p]^2`).**
For every odd prime `p ≥ 3` and every `n ≥ 1` with `p ∤ n`, the `n` distinct lines
`τ_j = rationalCircle p j` in `ℚ_[p]^2` satisfy ALL conditions of Krishna (2024, Def. 2.3),
including literal `ℚ_[p]`-diagonalizability of `S_τ` and the `p`-adic Cauchy–Schwarz inequality. -/
theorem regime2_def23_compliant_odd_prime
    {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p ∣ n)) :
    let τ : Fin n → Fin 2 → ℚ_[p] := fun j => rationalCircle p (j : ℤ_[p])
    IsKrishnaEquiangular 1 τ ∧
    (∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j) := by
  intro τ
  have hcont := regime2_rationalCircle_equiangular_continuum p
  have hdistinct : ∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j := by
    intro i j hij
    have hZ : (i : ℤ_[p]) = (j : ℤ_[p]) := hcont.2.2 (i : ℤ_[p]) (j : ℤ_[p]) hij
    have hQ : ((i : ℕ) : ℚ_[p]) = ((j : ℕ) : ℚ_[p]) := by
      have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hZ
      simpa using h
    exact Fin.ext (Nat.cast_injective hQ)
  refine ⟨⟨⟨fun j => hcont.1 (j : ℤ_[p]), fun i j _ => hcont.2.1 (i : ℤ_[p]) (j : ℤ_[p])⟩, ?_⟩,
    hdistinct⟩
  let A : ℚ_[p] := ∑ j : Fin n, τ j 0 * τ j 0
  let B : ℚ_[p] := ∑ j : Fin n, τ j 0 * τ j 1
  let C : ℚ_[p] := ∑ j : Fin n, τ j 1 * τ j 1
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ ((p : ℤ) ∣ 2) := by
      intro hd
      have hdN : p ∣ 2 := Int.ofNat_dvd.mp hd
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdN
      have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    simpa using padic_norm_int_eq_one_of_not_dvd (p := p) 2 hndvd
  have hn_norm : ‖(n : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ ((p : ℤ) ∣ (n : ℤ)) := fun hd => hpn (Int.ofNat_dvd.mp hd)
    simpa using padic_norm_int_eq_one_of_not_dvd (p := p) (n : ℤ) hndvd
  have hden_norm : ∀ j : Fin n, ‖(1 : ℚ_[p]) + ((p : ℚ_[p]) * (j : ℤ_[p])) ^ 2‖ = 1 := by
    intro j
    apply norm_one_add_lt_one
    rw [norm_pow]
    have hlt := norm_p_mul_int_lt_one (j : ℤ_[p])
    have := norm_nonneg ((p : ℚ_[p]) * ((j : ℤ_[p]) : ℚ_[p]))
    nlinarith
  have hτ0_le : ∀ j : Fin n, ‖τ j 0‖ ≤ 1 := by
    intro j
    simp only [τ, rationalCircle, Matrix.cons_val_zero, norm_div, hden_norm j, div_one]
    have hlt : ‖((p : ℚ_[p]) * (j : ℤ_[p])) ^ 2‖ < 1 := by
      rw [norm_pow]; have := norm_p_mul_int_lt_one (j : ℤ_[p])
      have := norm_nonneg ((p : ℚ_[p]) * ((j : ℤ_[p]) : ℚ_[p])); nlinarith
    have h1 : ‖(1 : ℚ_[p]) + (-(((p : ℚ_[p]) * (j : ℤ_[p])) ^ 2))‖ = 1 :=
      norm_one_add_lt_one (by rwa [norm_neg])
    rw [sub_eq_add_neg, h1]
  have hτ1_lt : ∀ j : Fin n, ‖τ j 1‖ < 1 := by
    intro j
    simp only [τ, rationalCircle, Matrix.cons_val_one, Matrix.cons_val_zero, norm_div, hden_norm j,
      div_one, norm_mul, h2_norm, one_mul]
    rw [← norm_mul]
    exact norm_p_mul_int_lt_one (j : ℤ_[p])
  have hB_lt : ‖B‖ < 1 := by
    refine padic_norm_sum_lt Finset.univ _ zero_lt_one (fun j _ => ?_)
    rw [norm_mul]
    calc ‖τ j 0‖ * ‖τ j 1‖ ≤ 1 * ‖τ j 1‖ := mul_le_mul_of_nonneg_right (hτ0_le j) (norm_nonneg _)
      _ < 1 := by linarith [hτ1_lt j]
  have hC_lt : ‖C‖ < 1 := by
    refine padic_norm_sum_lt Finset.univ _ zero_lt_one (fun j _ => ?_)
    rw [norm_mul]
    have hlt := hτ1_lt j
    have hnn := norm_nonneg (τ j 1)
    nlinarith
  have htr : A + C = (n : ℚ_[p]) := by
    have hsum : A + C = ∑ j : Fin n, padicDot (τ j) (τ j) := by
      dsimp only [A, C, padicDot]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Fin.sum_univ_two]
    rw [hsum]
    simp [τ, hcont.1]
  set Δ : ℚ_[p] := (A - C) ^ 2 + 4 * B ^ 2
  have hΔ_eq : Δ = (n : ℚ_[p]) ^ 2 + (-4 * (n : ℚ_[p]) * C + 4 * C ^ 2 + 4 * B ^ 2) := by
    have hAC : A - C = (n : ℚ_[p]) - 2 * C := by linear_combination htr
    dsimp only [Δ]; rw [hAC]; ring
  have hΔ_err_lt : ‖Δ - (n : ℚ_[p]) ^ 2‖ < 1 := by
    have hsub : Δ - (n : ℚ_[p]) ^ 2 = -4 * (n : ℚ_[p]) * C + 4 * C ^ 2 + 4 * B ^ 2 := by
      rw [hΔ_eq]; ring
    rw [hsub]
    have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
      have : (4 : ℚ_[p]) = 2 * 2 := by norm_num
      rw [this, norm_mul, h2_norm, mul_one]
    have h1 : ‖-4 * (n : ℚ_[p]) * C‖ < 1 := by
      rw [show (-4 : ℚ_[p]) * n * C = -(4 * n * C) by ring, norm_neg, norm_mul, norm_mul, h4, hn_norm]
      simpa using hC_lt
    have h2 : ‖4 * C ^ 2‖ < 1 := by
      rw [norm_mul, h4, one_mul, norm_pow]; have := norm_nonneg C; nlinarith
    have h3 : ‖4 * B ^ 2‖ < 1 := by
      rw [norm_mul, h4, one_mul, norm_pow]; have := norm_nonneg B; nlinarith
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt (lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h1 h2)) h3)
  have hΔ_norm : ‖Δ‖ = 1 := by
    have heq : Δ = (n : ℚ_[p]) ^ 2 + (Δ - (n : ℚ_[p]) ^ 2) := by ring
    have hn2 : ‖(n : ℚ_[p]) ^ 2‖ = 1 := by rw [norm_pow, hn_norm, one_pow]
    rw [heq, padic_norm_add_eq_left (by rw [hn2]; exact hΔ_err_lt), hn2]
  let Δint : ℤ_[p] := ⟨Δ, hΔ_norm.le⟩
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C Δint
  have hhensel_cond : ‖Polynomial.aeval (n : ℤ_[p]) F‖ < ‖Polynomial.aeval (n : ℤ_[p]) F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (n : ℤ_[p]) F = (n : ℤ_[p]) ^ 2 - Δint := by simp [F]
    have hFda : Polynomial.aeval (n : ℤ_[p]) F.derivative = 2 * (n : ℤ_[p]) := by
      have hd : F.derivative = 2 * Polynomial.X := by simp [F]; ring
      simp [hd]
    rw [hFa, hFda]
    have hderiv_norm : ‖(2 : ℤ_[p]) * (n : ℤ_[p])‖ = 1 := by
      change ‖(((2 : ℤ_[p]) * (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ = 1
      have h2c : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by norm_cast
      have hnc : ((n : ℤ_[p]) : ℚ_[p]) = n := by norm_cast
      rw [PadicInt.coe_mul, h2c, hnc, norm_mul, h2_norm, hn_norm, mul_one]
    rw [hderiv_norm, one_pow]
    change ‖((n : ℚ_[p]) ^ 2 - Δ)‖ < 1
    rwa [norm_sub_rev]
  obtain ⟨s, hs_root, -, -, -⟩ := hensels_lemma hhensel_cond
  have hs_sq : (s : ℚ_[p]) ^ 2 = Δ := by
    have hs1 : s ^ 2 = Δint := sub_eq_zero.mp (by simpa [F] using hs_root)
    simpa [Δint] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hs1
  have hs_ne : (s : ℚ_[p]) ≠ 0 := by
    intro h0
    have := hΔ_norm
    rw [← hs_sq, h0, zero_pow two_ne_zero, norm_zero] at this
    norm_num at this
  let ev₁ : ℚ_[p] := ((A + C) + (s : ℚ_[p])) / 2
  let ev₂ : ℚ_[p] := ((A + C) - (s : ℚ_[p])) / 2
  have hev_tr : ev₁ + ev₂ = A + C := by dsimp only [ev₁, ev₂]; ring
  have hev_det : ev₁ * ev₂ = A * C - B ^ 2 := by
    dsimp only [ev₁, ev₂]
    have h4 : ((A + C) + (s : ℚ_[p])) / 2 * (((A + C) - (s : ℚ_[p])) / 2) =
        ((A + C) ^ 2 - (s : ℚ_[p]) ^ 2) / 4 := by ring
    rw [h4, hs_sq]; dsimp only [Δ]; ring
  have hev_ne : ev₁ ≠ ev₂ := by
    intro heq
    dsimp only [ev₁, ev₂] at heq
    have h2ne : (2 : ℚ_[p]) ≠ 0 := by norm_num
    have hmul : (A + C) + (s : ℚ_[p]) = (A + C) - (s : ℚ_[p]) := by
      have := congrArg (· * 2) heq; simpa [div_mul_cancel₀ _ h2ne] using this
    have h2s : 2 * (s : ℚ_[p]) = 0 := by linear_combination hmul
    exact hs_ne ((mul_eq_zero.mp h2s).resolve_left h2ne)
  obtain ⟨P, hPunit, hPsim⟩ := symm2x2_similar_diag_of_vieta A B C ev₁ ev₂ hev_tr hev_det hev_ne
  refine ⟨P, ![ev₁, ev₂], hPunit, ?_, ?_⟩
  · rw [frameMatrix_dim2_eq τ]
    exact hPsim
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum_l : ev₁ + ev₂ = (n : ℚ_[p]) := by rw [hev_tr, htr]
    have hsq_l : ev₁ ^ 2 + ev₂ ^ 2 = ((n : ℚ_[p]) ^ 2 + Δ) / 2 := by
      have : ev₁ ^ 2 + ev₂ ^ 2 = ((A + C) ^ 2 + (s : ℚ_[p]) ^ 2) / 2 := by dsimp only [ev₁, ev₂]; ring
      rw [this, htr, hs_sq]
    have hsq_norm : ‖ev₁ ^ 2 + ev₂ ^ 2‖ = 1 := by
      rw [hsq_l, norm_div, h2_norm, div_one]
      have hrew : (n : ℚ_[p]) ^ 2 + Δ = 2 * (n : ℚ_[p]) ^ 2 + (Δ - (n : ℚ_[p]) ^ 2) := by ring
      have h2n2 : ‖2 * (n : ℚ_[p]) ^ 2‖ = 1 := by rw [norm_mul, norm_pow, h2_norm, hn_norm]; norm_num
      rw [hrew, padic_norm_add_eq_left (by rw [h2n2]; exact hΔ_err_lt), h2n2]
    simp only [Nat.cast_ofNat]
    rw [hsum_l, hn_norm, h2_norm, hsq_norm]
    norm_num

/-- **Theorem 2c (Full Krishna Def.-2.3 Refutation at `p = 2` in `ℚ_[2]^3` for Every Odd `n`).**
While odd `n` is forbidden in `ℚ_[2]^2` by `krishna_p2_d2_odd_impossible`, embedding the
step-`4` rational circle into `ℚ_[2]^3` (where `‖3‖_2 = 1`) yields arbitrarily large odd
families satisfying ALL conditions of Krishna (2024, Def. 2.3). -/
theorem regime2_def23_compliant_p2_dim3 {n : ℕ} (hn : Odd n) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let τ : Fin n → Fin 3 → ℚ_[2] := fun j =>
      let v := rationalCircle 2 (2 * (j : ℤ_[2]))
      ![v 0, v 1, 0]
    IsKrishnaEquiangular 1 τ ∧
    (∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro τ
  have hcont := regime2_rationalCircle_equiangular_continuum 2
  have hdot_eq : ∀ i j : Fin n,
      padicDot (τ i) (τ j) =
        padicDot (rationalCircle 2 (2 * (i : ℤ_[2]))) (rationalCircle 2 (2 * (j : ℤ_[2]))) := by
    intro i j
    simp [padicDot, τ, Fin.sum_univ_three, Fin.sum_univ_two]
  have hdistinct : ∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j := by
    intro i j hij
    have h2d : rationalCircle 2 (2 * (i : ℤ_[2])) = rationalCircle 2 (2 * (j : ℤ_[2])) ∨
        rationalCircle 2 (2 * (i : ℤ_[2])) = -rationalCircle 2 (2 * (j : ℤ_[2])) := by
      rcases hij with heq | hneg
      · left; ext k; fin_cases k
        · exact congrFun heq 0
        · exact congrFun heq 1
      · right; ext k; fin_cases k
        · exact congrFun hneg 0
        · exact congrFun hneg 1
    have hZ := hcont.2.2 _ _ h2d
    have hQ : (2 : ℚ_[2]) * ((i : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) * ((j : ℕ) : ℚ_[2]) := by
      have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hZ
      simpa using h
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ h2ne hQ))
  refine ⟨⟨⟨fun j => by rw [hdot_eq]; exact hcont.1 _, fun i j _ => by rw [hdot_eq]; exact hcont.2.1 _ _⟩, ?_⟩,
    hdistinct⟩
  let A : ℚ_[2] := ∑ j : Fin n, τ j 0 * τ j 0
  let B : ℚ_[2] := ∑ j : Fin n, τ j 0 * τ j 1
  let C : ℚ_[2] := ∑ j : Fin n, τ j 1 * τ j 1
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have h3_norm : ‖(3 : ℚ_[2])‖ = 1 := by
    simpa using padic_norm_int_eq_one_of_not_dvd (p := 2) 3 (by decide)
  have hndvd : ¬ ((2 : ℤ) ∣ (n : ℤ)) := by rcases hn with ⟨k, rfl⟩; omega
  have hn_norm : ‖(n : ℚ_[2])‖ = 1 := by
    simpa using padic_norm_int_eq_one_of_not_dvd (p := 2) (n : ℤ) hndvd
  have h4_norm : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = 2 * 2 := by norm_num
    rw [this, norm_mul, h2_norm]; norm_num
  have hu_le : ∀ j : Fin n, ‖((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
    intro j
    have heq : ((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = 4 * ((j : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_mul, show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast]; push_cast; ring
    rw [heq, norm_mul, h4_norm]
    have hj : ‖((j : ℤ_[2]) : ℚ_[2])‖ ≤ 1 := (j : ℤ_[2]).2
    nlinarith
  have hden_norm : ∀ j : Fin n,
      ‖(1 : ℚ_[2]) + (((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) ^ 2‖ = 1 := by
    intro j
    apply norm_one_add_lt_one
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_lt (hu_le j) (by norm_num)) two_ne_zero
  have hτ0_le : ∀ j : Fin n, ‖τ j 0‖ ≤ 1 := by
    intro j
    have hval : τ j 0 = (1 - (((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) ^ 2) /
        (1 + (((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) ^ 2) := rfl
    rw [hval, norm_div, hden_norm j, div_one]
    have hlt : ‖(((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_lt (hu_le j) (by norm_num)) two_ne_zero
    rw [sub_eq_add_neg, norm_one_add_lt_one (by rwa [norm_neg])]
  have hτ1_le : ∀ j : Fin n, ‖τ j 1‖ ≤ (8 : ℝ)⁻¹ := by
    intro j
    have hval : τ j 1 = (2 * (((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2]))) /
        (1 + (((2 : ℕ) : ℚ_[2]) * ((2 * (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) ^ 2) := rfl
    rw [hval, norm_div, hden_norm j, div_one, norm_mul, h2_norm]
    have := hu_le j
    nlinarith
  have hB_lt : ‖B‖ < (4 : ℝ)⁻¹ := by
    refine padic_norm_sum_lt Finset.univ _ (by norm_num) (fun j _ => ?_)
    rw [norm_mul]
    have h0 := hτ0_le j; have h1 := hτ1_le j; have := norm_nonneg (τ j 1)
    nlinarith
  have hC_lt : ‖C‖ < (16 : ℝ)⁻¹ := by
    refine padic_norm_sum_lt Finset.univ _ (by norm_num) (fun j _ => ?_)
    rw [norm_mul]
    have h1 := hτ1_le j; have := norm_nonneg (τ j 1)
    nlinarith
  have htr : A + C = (n : ℚ_[2]) := by
    have hsum : A + C = ∑ j : Fin n, padicDot (τ j) (τ j) := by
      dsimp only [A, C, padicDot]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [τ, Fin.sum_univ_three]
    rw [hsum]
    have h1 : ∀ j : Fin n, padicDot (τ j) (τ j) = 1 := fun j => by rw [hdot_eq]; exact hcont.1 _
    simp [h1]
  set Δ : ℚ_[2] := (A - C) ^ 2 + 4 * B ^ 2
  have hΔ_eq : Δ = (n : ℚ_[2]) ^ 2 + (-4 * (n : ℚ_[2]) * C + 4 * C ^ 2 + 4 * B ^ 2) := by
    have hAC : A - C = (n : ℚ_[2]) - 2 * C := by linear_combination htr
    dsimp only [Δ]; rw [hAC]; ring
  have hΔ_err_lt : ‖Δ - (n : ℚ_[2]) ^ 2‖ < (4 : ℝ)⁻¹ := by
    have hsub : Δ - (n : ℚ_[2]) ^ 2 = -4 * (n : ℚ_[2]) * C + 4 * C ^ 2 + 4 * B ^ 2 := by
      rw [hΔ_eq]; ring
    rw [hsub]
    have h1 : ‖-4 * (n : ℚ_[2]) * C‖ < (4 : ℝ)⁻¹ := by
      rw [show (-4 : ℚ_[2]) * n * C = -(4 * n * C) by ring, norm_neg, norm_mul, norm_mul, h4_norm, hn_norm]
      nlinarith [hC_lt]
    have h2 : ‖4 * C ^ 2‖ < (4 : ℝ)⁻¹ := by
      rw [norm_mul, h4_norm, norm_pow]; have := norm_nonneg C; nlinarith [hC_lt]
    have h3 : ‖4 * B ^ 2‖ < (4 : ℝ)⁻¹ := by
      rw [norm_mul, h4_norm, norm_pow]; have := norm_nonneg B; nlinarith [hB_lt]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _)
      (max_lt (lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h1 h2)) h3)
  have hΔ_norm : ‖Δ‖ = 1 := by
    have heq : Δ = (n : ℚ_[2]) ^ 2 + (Δ - (n : ℚ_[2]) ^ 2) := by ring
    have hn2 : ‖(n : ℚ_[2]) ^ 2‖ = 1 := by rw [norm_pow, hn_norm, one_pow]
    rw [heq, padic_norm_add_eq_left (by rw [hn2]; linarith [hΔ_err_lt]), hn2]
  let Δint : ℤ_[2] := ⟨Δ, hΔ_norm.le⟩
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C Δint
  have hhensel_cond : ‖Polynomial.aeval (n : ℤ_[2]) F‖ < ‖Polynomial.aeval (n : ℤ_[2]) F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (n : ℤ_[2]) F = (n : ℤ_[2]) ^ 2 - Δint := by simp [F]
    have hFda : Polynomial.aeval (n : ℤ_[2]) F.derivative = 2 * (n : ℤ_[2]) := by
      have hd : F.derivative = 2 * Polynomial.X := by simp [F]; ring
      simp [hd]
    rw [hFa, hFda]
    have hderiv_norm : ‖(2 : ℤ_[2]) * (n : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      change ‖(((2 : ℤ_[2]) * (n : ℤ_[2]) : ℤ_[2]) : ℚ_[2])‖ = (2 : ℝ)⁻¹
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      have hnc : ((n : ℤ_[2]) : ℚ_[2]) = n := by norm_cast
      rw [PadicInt.coe_mul, h2c, hnc, norm_mul, h2_norm, hn_norm, mul_one]
    rw [hderiv_norm]
    change ‖((n : ℚ_[2]) ^ 2 - Δ)‖ < ((2 : ℝ)⁻¹) ^ 2
    rw [norm_sub_rev]
    linarith [hΔ_err_lt]
  obtain ⟨s, hs_root, -, -, -⟩ := hensels_lemma hhensel_cond
  have hs_sq : (s : ℚ_[2]) ^ 2 = Δ := by
    have hs1 : s ^ 2 = Δint := sub_eq_zero.mp (by simpa [F] using hs_root)
    simpa [Δint] using congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hs1
  have hs_ne : (s : ℚ_[2]) ≠ 0 := by
    intro h0; have := hΔ_norm; rw [← hs_sq, h0, zero_pow two_ne_zero, norm_zero] at this; norm_num at this
  let ev₁ : ℚ_[2] := ((A + C) + (s : ℚ_[2])) / 2
  let ev₂ : ℚ_[2] := ((A + C) - (s : ℚ_[2])) / 2
  have hev_tr : ev₁ + ev₂ = A + C := by dsimp only [ev₁, ev₂]; ring
  have hev_det : ev₁ * ev₂ = A * C - B ^ 2 := by
    dsimp only [ev₁, ev₂]
    have h4 : ((A + C) + (s : ℚ_[2])) / 2 * (((A + C) - (s : ℚ_[2])) / 2) =
        ((A + C) ^ 2 - (s : ℚ_[2]) ^ 2) / 4 := by ring
    rw [h4, hs_sq]; dsimp only [Δ]; ring
  have hev_ne : ev₁ ≠ ev₂ := by
    intro heq
    dsimp only [ev₁, ev₂] at heq
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have hmul : (A + C) + (s : ℚ_[2]) = (A + C) - (s : ℚ_[2]) := by
      have := congrArg (· * 2) heq; simpa [div_mul_cancel₀ _ h2ne] using this
    exact hs_ne ((mul_eq_zero.mp (by linear_combination hmul : 2 * (s : ℚ_[2]) = 0)).resolve_left h2ne)
  obtain ⟨P2, hP2unit, hP2sim⟩ := symm2x2_similar_diag_of_vieta A B C ev₁ ev₂ hev_tr hev_det hev_ne
  let P3 : Matrix (Fin 3) (Fin 3) ℚ_[2] :=
    !![P2 0 0, P2 0 1, 0;
       P2 1 0, P2 1 1, 0;
       0,      0,      1]
  refine ⟨P3, ![ev₁, ev₂, 0], ?_, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    have hdet3 : P3.det = P2.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      dsimp only [P3]; simp
    rw [hdet3]
    exact isUnit_iff_ne_zero.mp hP2unit
  · ext a b
    have hS3 : frameMatrix τ = !![A, B, 0; B, C, 0; 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [frameMatrix, A, B, C, τ]
      refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hS3]
    have h00 := congrFun (congrFun hP2sim 0) 0
    have h01 := congrFun (congrFun hP2sim 0) 1
    have h10 := congrFun (congrFun hP2sim 1) 0
    have h11 := congrFun (congrFun hP2sim 1) 1
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    fin_cases a <;> fin_cases b <;>
      simp [P3, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
      simp_all
  · simp [Fin.sum_univ_three]
    have hsum_l : ev₁ + ev₂ = (n : ℚ_[2]) := by rw [hev_tr, htr]
    have hsq_l : ev₁ ^ 2 + ev₂ ^ 2 = ((n : ℚ_[2]) ^ 2 + Δ) / 2 := by
      have : ev₁ ^ 2 + ev₂ ^ 2 = ((A + C) ^ 2 + (s : ℚ_[2]) ^ 2) / 2 := by dsimp only [ev₁, ev₂]; ring
      rw [this, htr, hs_sq]
    have hsq_norm : ‖ev₁ ^ 2 + ev₂ ^ 2‖ = 1 := by
      rw [hsq_l, norm_div, h2_norm]
      have hrew : (n : ℚ_[2]) ^ 2 + Δ = 2 * (n : ℚ_[2]) ^ 2 + (Δ - (n : ℚ_[2]) ^ 2) := by ring
      have h2n2 : ‖2 * (n : ℚ_[2]) ^ 2‖ = (2 : ℝ)⁻¹ := by
        rw [norm_mul, norm_pow, h2_norm, hn_norm]; norm_num
      rw [hrew, padic_norm_add_eq_left (by rw [h2n2]; linarith [hΔ_err_lt]), h2n2]
      norm_num
    rw [hsum_l, hn_norm, h3_norm, hsq_norm]
    norm_num

/-- **Theorem 2d (Full Krishna Def.-2.3 Refutation in Minimal Dimension `ℚ_[2]^2` for Every `64 ∣ n`).**
Even in `ℚ_[2]^2` itself, taking `t_0 = 2` and `t_j = 4 j` (`1 ≤ j < n`) inside `rationalCircle 2`
yields `n` distinct `γ = 1` lines satisfying ALL conditions of Krishna (2024, Def. 2.3) for
every `n ≥ 1` with `64 ∣ n` — demonstrating unbounded cardinality in `ℚ_[2]^2` despite the
odd-`n` parity obstruction. -/
theorem regime2_def23_compliant_p2_dim2 {n : ℕ} (hn1 : 1 ≤ n) (h64 : 64 ∣ n) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let t_fn : Fin n → ℤ_[2] := fun j => if j.val = 0 then 2 else 4 * (j.val : ℤ_[2])
    let τ : Fin n → Fin 2 → ℚ_[2] := fun j => rationalCircle 2 (t_fn j)
    IsKrishnaEquiangular 1 τ ∧
    (∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro t_fn τ
  have hcont := regime2_rationalCircle_equiangular_continuum 2
  have hdistinct : ∀ i j : Fin n, τ i = τ j ∨ τ i = -τ j → i = j := by
    intro i j hij
    have hZ : t_fn i = t_fn j := hcont.2.2 _ _ hij
    have hQ : (t_fn i : ℚ_[2]) = (t_fn j : ℚ_[2]) := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hZ
    dsimp only [t_fn] at hQ
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceIte, PadicInt.coe_mul] at hQ
      have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
      have h4_le : ‖((4 : ℤ_[2]) : ℚ_[2]) * ((j.val : ℤ_[2]) : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
        have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = 2 * 2 := by
          rw [show ((4 : ℤ_[2]) : ℚ_[2]) = 4 by norm_cast]; norm_num
        rw [norm_mul, h4c, norm_mul, h2_norm]
        have := (j.val : ℤ_[2]).2
        nlinarith
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2c] at hQ
      rw [← hQ, h2_norm] at h4_le
      norm_num at h4_le
    · simp only [hi, hj, ↓reduceIte, PadicInt.coe_mul] at hQ
      have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
      have h4_le : ‖((4 : ℤ_[2]) : ℚ_[2]) * ((i.val : ℤ_[2]) : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ := by
        have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = 2 * 2 := by
          rw [show ((4 : ℤ_[2]) : ℚ_[2]) = 4 by norm_cast]; norm_num
        rw [norm_mul, h4c, norm_mul, h2_norm]
        have := (i.val : ℤ_[2]).2
        nlinarith
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2c] at hQ
      rw [hQ, h2_norm] at h4_le
      norm_num at h4_le
    · simp only [hi, hj, ↓reduceIte, PadicInt.coe_mul] at hQ
      have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by norm_cast
      have h4ne : (4 : ℚ_[2]) ≠ 0 := by norm_num
      have hi_c : ((i.val : ℤ_[2]) : ℚ_[2]) = (i.val : ℚ_[2]) := by norm_cast
      have hj_c : ((j.val : ℤ_[2]) : ℚ_[2]) = (j.val : ℚ_[2]) := by norm_cast
      rw [h4c, hi_c, hj_c] at hQ
      exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ h4ne hQ))
  refine ⟨⟨⟨fun j => hcont.1 (t_fn j), fun i j _ => hcont.2.1 (t_fn i) (t_fn j)⟩, ?_⟩, hdistinct⟩
  let A : ℚ_[2] := ∑ j : Fin n, τ j 0 * τ j 0
  let B : ℚ_[2] := ∑ j : Fin n, τ j 0 * τ j 1
  let C : ℚ_[2] := ∑ j : Fin n, τ j 1 * τ j 1
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hpow2 : ∀ k : ℕ, ‖((2 : ℚ_[2]) ^ k)‖ = ((2 : ℝ) ^ k)⁻¹ := by
    intro k; rw [norm_pow, h2_norm, inv_pow]
  have htr : A + C = (n : ℚ_[2]) := by
    have hsum : A + C = ∑ j : Fin n, padicDot (τ j) (τ j) := by
      dsimp only [A, C, padicDot]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by simp [Fin.sum_univ_two])
    rw [hsum]; simp [τ, hcont.1]
  let i0 : Fin n := ⟨0, hn1⟩
  -- Compute τ i0 = (-15/17, 8/17) explicitly!
  have hτi0_0 : τ i0 0 = (-15 : ℚ_[2]) / 17 := by
    simp only [τ, i0, t_fn, rationalCircle, ↓reduceIte, Matrix.cons_val_zero]
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2c]; norm_num
  have hτi0_1 : τ i0 1 = (8 : ℚ_[2]) / 17 := by
    simp only [τ, i0, t_fn, rationalCircle, ↓reduceIte, Matrix.cons_val_one]
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2c]; norm_num
  -- For j ≠ i0, u_j = 8 * j.val has ‖u_j‖ ≤ 1/8, so ‖τ j 1‖ ≤ 1/16 and ‖τ j 0‖ ≤ 1.
  have hden_norm : ∀ j : Fin n, ‖(1 : ℚ_[2]) + (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])) ^ 2‖ = 1 := by
    intro j
    apply norm_one_add_lt_one
    rw [norm_pow]; have := norm_p_mul_int_lt_one (t_fn j)
    have := norm_nonneg (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])); nlinarith
  have hτ0_le : ∀ j : Fin n, ‖τ j 0‖ ≤ 1 := by
    intro j
    have hval : τ j 0 = (1 - (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])) ^ 2) /
        (1 + (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])) ^ 2) := rfl
    rw [hval, norm_div, hden_norm j, div_one]
    have hlt : ‖(((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])) ^ 2‖ < 1 := by
      rw [norm_pow]; have := norm_p_mul_int_lt_one (t_fn j)
      have := norm_nonneg (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])); nlinarith
    rw [sub_eq_add_neg, norm_one_add_lt_one (by rwa [norm_neg])]
  have hτ1_ne0 : ∀ j : Fin n, j ≠ i0 → ‖τ j 1‖ ≤ (16 : ℝ)⁻¹ := by
    intro j hj
    have hjval : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hval : τ j 1 = (2 * (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2]))) /
        (1 + (((2 : ℕ) : ℚ_[2]) * (t_fn j : ℚ_[2])) ^ 2) := rfl
    rw [hval, norm_div, hden_norm j, div_one]
    have ht : (t_fn j : ℚ_[2]) = 4 * ((j.val : ℤ_[2]) : ℚ_[2]) := by
      dsimp only [t_fn]; rw [if_neg hjval, PadicInt.coe_mul]; push_cast; rfl
    rw [ht]
    have heq : (2 : ℚ_[2]) * (((2 : ℕ) : ℚ_[2]) * (4 * ((j.val : ℤ_[2]) : ℚ_[2]))) =
        (2 : ℚ_[2]) ^ 4 * ((j.val : ℤ_[2]) : ℚ_[2]) := by push_cast; ring
    rw [heq, norm_mul, hpow2 4]
    have h1 := (j.val : ℤ_[2]).2
    norm_num at h1 ⊢; nlinarith
  -- Thus B = τ i0 0 * τ i0 1 + B_rest with ‖B_rest‖ ≤ 1/16, while τ i0 0 * τ i0 1 = -120/289 has norm 1/8!
  have h17_norm : ‖(17 : ℚ_[2])‖ = 1 := by
    simpa using padic_norm_int_eq_one_of_not_dvd (p := 2) 17 (by decide)
  have h15_norm : ‖(-15 : ℚ_[2])‖ = 1 := by
    simpa using padic_norm_int_eq_one_of_not_dvd (p := 2) (-15) (by decide)
  have hB0_norm : ‖τ i0 0 * τ i0 1‖ = (8 : ℝ)⁻¹ := by
    rw [hτi0_0, hτi0_1, norm_mul, norm_div, norm_div, h15_norm, h17_norm]
    have h8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
      have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
      rw [this, hpow2 3]; norm_num
    rw [h8]; norm_num
  have hB_rest_le : ‖∑ j ∈ Finset.univ.erase i0, τ j 0 * τ j 1‖ < (8 : ℝ)⁻¹ := by
    refine padic_norm_sum_lt (Finset.univ.erase i0) _ (by norm_num) (fun j hj => ?_)
    have hne : j ≠ i0 := Finset.ne_of_mem_erase hj
    rw [norm_mul]
    have h0 := hτ0_le j; have h1 := hτ1_ne0 j hne; have := norm_nonneg (τ j 1)
    nlinarith
  have hB_norm : ‖B‖ = (8 : ℝ)⁻¹ := by
    have hBsplit : B = τ i0 0 * τ i0 1 + ∑ j ∈ Finset.univ.erase i0, τ j 0 * τ j 1 := by
      dsimp only [B]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    rw [hBsplit, padic_norm_add_eq_left (by rw [hB0_norm]; exact hB_rest_le), hB0_norm]
  -- Also ‖C‖ ≤ 1/64 and ‖n‖ ≤ 1/64!
  have hC_le : ‖C‖ < (32 : ℝ)⁻¹ := by
    refine padic_norm_sum_lt Finset.univ _ (by norm_num) (fun j _ => ?_)
    rw [norm_mul]
    by_cases hj : j = i0
    · subst hj
      rw [hτi0_1, norm_div, h17_norm, div_one]
      have h8 : ‖(8 : ℚ_[2])‖ = (8 : ℝ)⁻¹ := by
        have : (8 : ℚ_[2]) = (2 : ℚ_[2]) ^ 3 := by norm_num
        rw [this, hpow2 3]; norm_num
      rw [h8]; norm_num
    · have h1 := hτ1_ne0 j hj; have := norm_nonneg (τ j 1); nlinarith
  have hn_le : ‖(n : ℚ_[2])‖ ≤ (64 : ℝ)⁻¹ := by
    rcases h64 with ⟨k, rfl⟩
    have h64c : ((64 * k : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) ^ 6 * ((k : ℤ_[2]) : ℚ_[2]) := by
      push_cast; ring
    rw [h64c, norm_mul, hpow2 6]
    have hk := (k : ℤ_[2]).2
    norm_num at hk ⊢; nlinarith
  -- Now Δ = (A - C)^2 + 4 B^2 = (n - 2 C)^2 + 4 B^2.
  -- Here ‖2 B‖ = 1/16, so ‖4 B^2‖ = 1/256; while ‖n - 2 C‖ ≤ max(1/64, (1/2)*(1/32)) < 1/32,
  -- wait: ‖2 C‖ < 1/64 => ‖n - 2 C‖ ≤ 1/64 => ‖(n - 2 C)^2‖ ≤ 1/4096 = 2^{-12}!
  -- Therefore ‖Δ - (2 B)^2‖ ≤ 2^{-12} < 2^{-10} = ‖2 * (2 B)‖^2 = (2^{-5})^2!
  -- Hensel's lemma lifts sqrt(Δ) directly from a_0 = 2 B (after dividing by 2^4 = 16 so u = 2B / 16 is a unit)!
  set Δ : ℚ_[2] := (A - C) ^ 2 + 4 * B ^ 2
  have hAC_norm : ‖A - C‖ ≤ (64 : ℝ)⁻¹ := by
    have hAC : A - C = (n : ℚ_[2]) + (-(2 * C)) := by linear_combination htr
    rw [hAC]
    refine (Padic.nonarchimedean _ _).trans (max_le hn_le ?_)
    rw [norm_neg, norm_mul, h2_norm]
    linarith [hC_le]
  have hAC2_le : ‖(A - C) ^ 2‖ ≤ (4096 : ℝ)⁻¹ := by
    rw [norm_pow]; have := norm_nonneg (A - C); nlinarith [hAC_norm]
  -- Rescale by 1/16 = 2^(-4): u0 = (2 * B) / 16 ∈ ℤ_[2]^× has ‖u0‖ = 1,
  -- and Δ_sc = Δ / 256 has ‖Δ_sc - u0^2‖ = ‖(A - C)^2 / 256‖ ≤ 1/16 < 1/4 = ‖2 u0‖^2!
  let u0Q : ℚ_[2] := (2 * B) / 16
  have hu0_norm : ‖u0Q‖ = 1 := by
    dsimp only [u0Q]
    have h16 : (16 : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 := by norm_num
    rw [norm_div, norm_mul, h2_norm, hB_norm, h16, hpow2 4]
    norm_num
  let u0 : ℤ_[2] := ⟨u0Q, hu0_norm.le⟩
  let ΔscQ : ℚ_[2] := Δ / 256
  have h256_norm : ‖(256 : ℚ_[2])‖ = (256 : ℝ)⁻¹ := by
    have : (256 : ℚ_[2]) = (2 : ℚ_[2]) ^ 8 := by norm_num
    rw [this, hpow2 8]; norm_num
  have hΔsc_diff : ‖ΔscQ - u0Q ^ 2‖ ≤ (16 : ℝ)⁻¹ := by
    have hsub : ΔscQ - u0Q ^ 2 = (A - C) ^ 2 / 256 := by
      dsimp only [ΔscQ, u0Q, Δ]; ring
    rw [hsub, norm_div, h256_norm]
    norm_num at hAC2_le ⊢
    nlinarith
  have hΔsc_norm : ‖ΔscQ‖ = 1 := by
    have heq : ΔscQ = u0Q ^ 2 + (ΔscQ - u0Q ^ 2) := by ring
    have hu2 : ‖u0Q ^ 2‖ = 1 := by rw [norm_pow, hu0_norm, one_pow]
    rw [heq, padic_norm_add_eq_left (by rw [hu2]; linarith [hΔsc_diff]), hu2]
  let Δsc : ℤ_[2] := ⟨ΔscQ, hΔsc_norm.le⟩
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C Δsc
  have hhensel_cond : ‖Polynomial.aeval u0 F‖ < ‖Polynomial.aeval u0 F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval u0 F = u0 ^ 2 - Δsc := by simp [F]
    have hFda : Polynomial.aeval u0 F.derivative = 2 * u0 := by
      have hd : F.derivative = 2 * Polynomial.X := by simp [F]; ring
      simp [hd]
    rw [hFa, hFda]
    have hderiv : ‖(2 : ℤ_[2]) * u0‖ = (2 : ℝ)⁻¹ := by
      change ‖(((2 : ℤ_[2]) * u0 : ℤ_[2]) : ℚ_[2])‖ = (2 : ℝ)⁻¹
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [PadicInt.coe_mul, h2c, norm_mul, h2_norm]
      change (2 : ℝ)⁻¹ * ‖u0Q‖ = (2 : ℝ)⁻¹
      rw [hu0_norm, mul_one]
    rw [hderiv]
    change ‖u0Q ^ 2 - ΔscQ‖ < ((2 : ℝ)⁻¹) ^ 2
    rw [norm_sub_rev]
    linarith [hΔsc_diff]
  obtain ⟨s0, hs0_root, -, -, -⟩ := hensels_lemma hhensel_cond
  have hs0_sq : (s0 : ℚ_[2]) ^ 2 = ΔscQ := by
    have hs1 : s0 ^ 2 = Δsc := sub_eq_zero.mp (by simpa [F] using hs0_root)
    simpa [Δsc] using congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hs1
  let s : ℚ_[2] := 16 * (s0 : ℚ_[2])
  have hs_sq : s ^ 2 = Δ := by
    dsimp only [s, ΔscQ] at hs0_sq ⊢
    have h1 : 256 * (s0 : ℚ_[2]) ^ 2 = Δ := by rw [hs0_sq]; ring
    linear_combination h1
  have hΔ_norm : ‖Δ‖ = (256 : ℝ)⁻¹ := by
    have h1 : ‖Δ / 256‖ = 1 := hΔsc_norm
    rw [norm_div, h256_norm] at h1
    norm_num at h1 ⊢; linarith
  have hs_ne : s ≠ 0 := by
    intro h0; have := hΔ_norm; rw [← hs_sq, h0, zero_pow two_ne_zero, norm_zero] at this; norm_num at this
  let ev₁ : ℚ_[2] := ((A + C) + s) / 2
  let ev₂ : ℚ_[2] := ((A + C) - s) / 2
  have hev_tr : ev₁ + ev₂ = A + C := by dsimp only [ev₁, ev₂]; ring
  have hev_det : ev₁ * ev₂ = A * C - B ^ 2 := by
    dsimp only [ev₁, ev₂]
    have h4 : ((A + C) + s) / 2 * (((A + C) - s) / 2) = ((A + C) ^ 2 - s ^ 2) / 4 := by ring
    rw [h4, hs_sq]; dsimp only [Δ]; ring
  have hev_ne : ev₁ ≠ ev₂ := by
    intro heq
    dsimp only [ev₁, ev₂] at heq
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have hmul : (A + C) + s = (A + C) - s := by
      have := congrArg (· * 2) heq; simpa [div_mul_cancel₀ _ h2ne] using this
    exact hs_ne ((mul_eq_zero.mp (by linear_combination hmul : 2 * s = 0)).resolve_left h2ne)
  obtain ⟨P, hPunit, hPsim⟩ := symm2x2_similar_diag_of_vieta A B C ev₁ ev₂ hev_tr hev_det hev_ne
  refine ⟨P, ![ev₁, ev₂], hPunit, ?_, ?_⟩
  · rw [frameMatrix_dim2_eq τ]; exact hPsim
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum_l : ev₁ + ev₂ = (n : ℚ_[2]) := by rw [hev_tr, htr]
    have hsq_l : ev₁ ^ 2 + ev₂ ^ 2 = (Δ + (n : ℚ_[2]) ^ 2) / 2 := by
      have : ev₁ ^ 2 + ev₂ ^ 2 = ((A + C) ^ 2 + s ^ 2) / 2 := by dsimp only [ev₁, ev₂]; ring
      rw [this, htr, hs_sq]; ring
    have hn2_lt : ‖(n : ℚ_[2]) ^ 2‖ < ‖Δ‖ := by
      rw [norm_pow, hΔ_norm]; have := norm_nonneg (n : ℚ_[2]); nlinarith [hn_le]
    have hsq_norm : ‖ev₁ ^ 2 + ev₂ ^ 2‖ = (128 : ℝ)⁻¹ := by
      rw [hsq_l, norm_div, h2_norm, padic_norm_add_eq_left hn2_lt, hΔ_norm]
      norm_num
    simp only [Nat.cast_ofNat]
    rw [hsum_l, h2_norm, hsq_norm]
    have := norm_nonneg (n : ℚ_[2])
    nlinarith [hn_le]

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

local instance instFactPrime5RegimeII : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Witness 2a: `24` full Def.-2.3-compliant `γ = 1` lines in `ℚ_[5]^2` (beating real Gerzon `3` by `8×`). -/
example :
    let τ : Fin 24 → Fin 2 → ℚ_[5] := fun j => rationalCircle 5 (j : ℤ_[5])
    IsKrishnaEquiangular 1 τ ∧ (∀ i j : Fin 24, τ i = τ j ∨ τ i = -τ j → i = j) :=
  regime2_def23_compliant_odd_prime (p := 5) (n := 24) (by decide) (by decide)

/-- Witness 2b: `64` full Def.-2.3-compliant `γ = 1` lines in `ℚ_[2]^2` (beating real Gerzon `3` by `21.3×`). -/
example :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let t_fn : Fin 64 → ℤ_[2] := fun j => if j.val = 0 then 2 else 4 * (j.val : ℤ_[2])
    let τ : Fin 64 → Fin 2 → ℚ_[2] := fun j => rationalCircle 2 (t_fn j)
    IsKrishnaEquiangular 1 τ ∧ (∀ i j : Fin 64, τ i = τ j ∨ τ i = -τ j → i = j) :=
  regime2_def23_compliant_p2_dim2 (n := 64) (by decide) (by decide)

end Witnesses

end PadicEquiangular
