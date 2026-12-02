import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic
import PadicEquiangular.Defs

/-!
# Regime I ($\gamma < 1$): Sharp Dimension Cap $n \le d$ and Universal Hensel Sharpness

Proves:
- `regime1_gram_mod_p_identity_forces_le_dim`: any unrestricted $p$-adic family in `ℚ_[p]^d`
  with `⟨τ_i, τ_i⟩ = 1` and `‖⟨τ_i, τ_j⟩‖ < 1` (`i ≠ j`) satisfies `n ≤ d`.
- `regime1_sharp_orthonormal`: sharpness `n = d` at `γ = 0`.
- `regime1_sharp_positive_gamma`: universal Hensel-lifted sharpness `n = d` at every
  `γ = p^{-m}` (`m ≥ 1` for odd `p`, `m ≥ 3` for `p = 2`) in every dimension `d ≥ 1`.
-/

namespace PadicEquiangular

open scoped BigOperators

/-- Symmetry of the standard dot product. -/
lemma padicDot_comm {R : Type*} [CommSemiring R] {d : ℕ} (x y : Fin d → R) :
    padicDot x y = padicDot y x := by
  unfold padicDot
  exact Finset.sum_congr rfl (fun r _ => mul_comm (x r) (y r))

/-- Ultrametric equality of norm when `‖y‖ < ‖x‖` in `ℚ_[p]`. -/
lemma padic_norm_add_eq_left {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (Padic.nonarchimedean x y).trans (max_le (le_refl _) h.le)
  · have hrev : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      have heq : x = (x + y) + (-y) := by ring
      conv_lhs => rw [heq]
      simpa [norm_neg] using Padic.nonarchimedean (x + y) (-y)
    rcases le_max_iff.mp hrev with h1 | h2
    · exact h1
    · exact absurd h2 (not_le.mpr h)

/-- Ultrametric bound for finite sums in `ℚ_[p]`: if every term has norm `< c` (`c > 0`),
then the sum has norm `< c`. -/
lemma padic_norm_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    {c : ℝ} (hc : 0 < c) (hf : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `p ∤ z` implies `‖(z : ℚ_[p])‖ = 1` for `z : ℤ`. -/
lemma padic_norm_int_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] (z : ℤ) (hz : ¬ ((p : ℤ) ∣ z)) :
    ‖(z : ℚ_[p])‖ = 1 := by
  have hndvd : ¬ ((p : ℤ_[p]) ∣ (z : ℤ_[p])) := by
    intro hd
    have hd1 : (p : ℤ_[p]) ^ 1 ∣ (z : ℤ_[p]) := by simpa using hd
    rw [PadicInt.pow_p_dvd_int_iff] at hd1
    exact hz (by simpa using hd1)
  have hnotlt : ¬ ‖(z : ℤ_[p])‖ < 1 := by
    rwa [PadicInt.norm_lt_one_iff_dvd]
  have hle : ‖(z : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- Helper: `‖(z : ℤ_[p])‖ = 1` for `p ∤ z`. -/
lemma padicInt_norm_int_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] (z : ℤ) (hz : ¬ ((p : ℤ) ∣ z)) :
    ‖(z : ℤ_[p])‖ = 1 :=
  padic_norm_int_eq_one_of_not_dvd z hz

/-- Helper: `‖1 + x‖ = 1` whenever `‖x‖ < 1` in `ℚ_[p]`. -/
lemma norm_one_add_lt_one {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ‖(1 : ℚ_[p]) + x‖ = 1 := by
  simpa [norm_one] using padic_norm_add_eq_left (x := (1 : ℚ_[p])) (y := x) (by simpa [norm_one] using hx)

/-- **Theorem 1a (Regime I: `γ < 1` Sharp Dimension Cap `n ≤ d`).**
If `⟨τ_i, τ_i⟩ = 1` and `‖⟨τ_i, τ_j⟩‖ < 1` for all `i ≠ j`, then the Gram matrix reduces
to `I_n` modulo `p`, forcing linear independence over `ℚ_[p]` and `n ≤ d`. -/
theorem regime1_gram_mod_p_identity_forces_le_dim
    {p : ℕ} [Fact p.Prime] {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p])
    (hdiag : ∀ i, padicDot (τ i) (τ i) = 1)
    (hoff : ∀ i j, i ≠ j → ‖padicDot (τ i) (τ j)‖ < 1) :
    LinearIndependent ℚ_[p] τ ∧ n ≤ d := by
  let Gint : Matrix (Fin n) (Fin n) ℤ_[p] := fun i j =>
    ⟨padicDot (τ i) (τ j), by
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · exact (hoff i j hij).le⟩
  have hGint_mod : Gint.map (PadicInt.toZMod (p := p)) = (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : Gint i i = 1 := Subtype.ext (hdiag i)
      simp [h1]
    · simp only [hij, ↓reduceIte]
      have hlt : ‖Gint i j‖ < 1 := hoff i j hij
      have hdvd : (p : ℤ_[p]) ∣ Gint i j := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have hmem : Gint i j ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
        exact hdvd
      rw [← PadicInt.ker_toZMod] at hmem
      exact hmem
  have hdet_ne : Gint.det ≠ 0 := by
    intro h0
    have hmap : PadicInt.toZMod Gint.det = 0 := by rw [h0, map_zero]
    have hdet_map : PadicInt.toZMod Gint.det = (Gint.map (PadicInt.toZMod (p := p))).det :=
      RingHom.map_det (PadicInt.toZMod (p := p)) Gint
    rw [hdet_map, hGint_mod, Matrix.det_one] at hmap
    exact one_ne_zero hmap
  have hli : LinearIndependent ℚ_[p] τ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hGmul : (Gint.map (PadicInt.Coe.ringHom (p := p))).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have hsum : ∑ j : Fin n, padicDot (τ i) (τ j) * c j =
          padicDot (τ i) (∑ j : Fin n, c j • τ j) := by
        unfold padicDot
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => by ring))
      change ∑ j : Fin n, padicDot (τ i) (τ j) * c j = 0
      rw [hsum, hc]
      simp [padicDot]
    have hdetQ : (Gint.map (PadicInt.Coe.ringHom (p := p))).det ≠ 0 := by
      have hdet_map : (Gint.map (PadicInt.Coe.ringHom (p := p))).det =
          PadicInt.Coe.ringHom Gint.det :=
        (RingHom.map_det (PadicInt.Coe.ringHom (p := p)) Gint).symm
      rw [hdet_map]
      exact PadicInt.coe_ne_zero.mpr hdet_ne
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetQ hGmul
    intro i
    exact congrFun hc0 i
  refine ⟨hli, ?_⟩
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_pi] using hcard

/-- **Theorem 1b (Regime I Sharpness at `γ = 0`).**
The standard orthonormal basis achieves `n = d` at `γ = 0 < 1`. -/
theorem regime1_sharp_orthonormal (p d : ℕ) [Fact p.Prime] :
    ∃ τ : Fin d → Fin d → ℚ_[p], IsUnrestrictedEquiangular 0 τ := by
  refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_⟩
  · intro i
    unfold padicDot
    simp
  · intro i j hij
    unfold padicDot
    have h0 : ∑ r : Fin d, (if i = r then (1 : ℚ_[p]) else 0) * (if j = r then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun r _ => ?_)
      by_cases hir : i = r
      · subst hir; simp [hij.symm]
      · simp [hir]
    rw [h0, norm_zero]

/-- **Theorem 1c (Regime I Universal Positive-Angle Sharpness via Hensel Lifting).**
For every prime `p`, every dimension `d ≥ 1`, and every `m` with `m ≥ 1` (for odd `p`) or
`m ≥ 3` (for `p = 2`), there exists an explicit equicorrelated family `τ_i = a e_i + b 1`
of `d` unit vectors in `ℚ_[p]^d` with `⟨τ_i, τ_j⟩ = p^m` (`i ≠ j`), hence
`‖⟨τ_i, τ_j⟩‖ = p^{-m} ∈ (0, 1)`. -/
theorem regime1_sharp_positive_gamma (p d m : ℕ) [Fact p.Prime]
    (hm : if p = 2 then 3 ≤ m else 1 ≤ m) :
    ∃ τ : Fin d → Fin d → ℚ_[p],
      IsUnrestrictedEquiangular (((p : ℝ) ^ m)⁻¹) τ ∧
      ∀ i j, i ≠ j → padicDot (τ i) (τ j) = (p : ℚ_[p]) ^ m := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have h2norm_sq : ‖((p : ℤ_[p]) ^ m)‖ < ‖(2 : ℤ_[p])‖ ^ 2 := by
    change ‖((p : ℚ_[p]) ^ m)‖ < ‖(2 : ℚ_[p])‖ ^ 2
    rw [norm_pow, Padic.norm_p]
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl] at hm
      have h2p : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
        simpa using (Padic.norm_p (p := 2))
      rw [h2p]
      have hlt : ((2 : ℝ)⁻¹) ^ m < ((2 : ℝ)⁻¹) ^ 2 := by
        exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
      exact hlt
    · rw [if_neg hp2] at hm
      have hndvd : ¬ ((p : ℤ) ∣ 2) := by
        intro hd
        have hdN : p ∣ 2 := Int.ofNat_dvd.mp hd
        have hle := Nat.le_of_dvd (by decide) hdN
        have hge := hp_prime.two_le
        omega
      have h2one : ‖(2 : ℚ_[p])‖ = 1 := by
        simpa using padic_norm_int_eq_one_of_not_dvd (p := p) 2 hndvd
      rw [h2one, one_pow]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1) (by omega)
  -- Step 1: Lift a ∈ ℤ_[p] with a^2 = 1 - p^m and ‖a‖ = 1 via Hensel's lemma.
  let F1 : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C (1 - (p : ℤ_[p]) ^ m)
  have hcond1 : ‖Polynomial.aeval (1 : ℤ_[p]) F1‖ < ‖Polynomial.aeval (1 : ℤ_[p]) F1.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (1 : ℤ_[p]) F1 = (p : ℤ_[p]) ^ m := by simp [F1]
    have hFda : Polynomial.aeval (1 : ℤ_[p]) F1.derivative = (2 : ℤ_[p]) := by
      have hd : F1.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X := by
        dsimp only [F1]
        rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X_pow]
        simp
      rw [hd]; simp
    rw [hFa, hFda]
    exact h2norm_sq
  obtain ⟨a, ha_root, -, -, -⟩ := hensels_lemma hcond1
  have ha_sq : a ^ 2 = 1 - (p : ℤ_[p]) ^ m := sub_eq_zero.mp (by simpa [F1] using ha_root)
  have ha_norm : ‖a‖ = 1 := by
    have hpm_lt : ‖-((p : ℚ_[p]) ^ m)‖ < 1 := by
      rw [norm_neg, norm_pow, Padic.norm_p]
      have hm1 : 1 ≤ m := by split_ifs at hm <;> omega
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1) (by omega)
    have hsq_norm : ‖(a : ℚ_[p]) ^ 2‖ = 1 := by
      have hcoe : (a : ℚ_[p]) ^ 2 = 1 + (-((p : ℚ_[p]) ^ m)) := by
        have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ha_sq
        simpa [sub_eq_add_neg] using h
      rw [hcoe]
      exact norm_one_add_lt_one hpm_lt
    rw [norm_pow] at hsq_norm
    have hnn : 0 ≤ ‖(a : ℚ_[p])‖ := norm_nonneg _
    have h1 : ‖(a : ℚ_[p])‖ = 1 := by nlinarith
    exact h1
  -- Step 2: Lift b ∈ ℤ_[p] solving d * b^2 + 2 * a * b - p^m = 0 from b_0 = 0 via Hensel's lemma.
  let F2 : Polynomial ℤ_[p] :=
    Polynomial.C (d : ℤ_[p]) * Polynomial.X ^ 2 + Polynomial.C (2 * a) * Polynomial.X -
      Polynomial.C ((p : ℤ_[p]) ^ m)
  have hcond2 : ‖Polynomial.aeval (0 : ℤ_[p]) F2‖ < ‖Polynomial.aeval (0 : ℤ_[p]) F2.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (0 : ℤ_[p]) F2 = -((p : ℤ_[p]) ^ m) := by simp [F2]
    have hFda : Polynomial.aeval (0 : ℤ_[p]) F2.derivative = 2 * a := by
      have hd : F2.derivative = Polynomial.C (d : ℤ_[p]) * (Polynomial.C (2 : ℤ_[p]) * Polynomial.X) + Polynomial.C (2 * a) := by
        dsimp only [F2]
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          Polynomial.derivative_X]
        simp
      rw [hd]; simp
    rw [hFa, hFda, norm_neg, norm_mul, ha_norm, mul_one]
    exact h2norm_sq
  obtain ⟨b, hb_root, -, -, -⟩ := hensels_lemma hcond2
  have hb_eq : (d : ℚ_[p]) * (b : ℚ_[p]) ^ 2 + 2 * (a : ℚ_[p]) * (b : ℚ_[p]) = (p : ℚ_[p]) ^ m := by
    have h0 : (d : ℤ_[p]) * b ^ 2 + 2 * a * b - (p : ℤ_[p]) ^ m = 0 := by
      simpa [F2, mul_comm, mul_left_comm, mul_assoc] using hb_root
    have h1 := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (sub_eq_zero.mp h0)
    push_cast at h1
    exact h1
  have ha_eqQ : (a : ℚ_[p]) ^ 2 = 1 - (p : ℚ_[p]) ^ m := by
    have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ha_sq
    simpa using h
  -- Step 3: Define τ_i = a e_i + b 1 and verify inner products directly.
  let τ : Fin d → Fin d → ℚ_[p] := fun i r => if i = r then (a : ℚ_[p]) + (b : ℚ_[p]) else (b : ℚ_[p])
  have hdot_off : ∀ i j : Fin d, i ≠ j → padicDot (τ i) (τ j) = (p : ℚ_[p]) ^ m := by
    intro i j hij
    unfold padicDot
    have hrewrite : ∀ r : Fin d, τ i r * τ j r =
        (b : ℚ_[p]) ^ 2 + (if i = r then (a : ℚ_[p]) * (b : ℚ_[p]) else 0) +
        (if j = r then (a : ℚ_[p]) * (b : ℚ_[p]) else 0) := by
      intro r
      dsimp only [τ]
      by_cases hir : i = r
      · subst hir
        simp [hij.symm]; ring
      · by_cases hjr : j = r
        · subst hjr
          simp [hir]; ring
        · simp [hir, hjr]; ring
    simp_rw [hrewrite, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linear_combination hb_eq
  refine ⟨τ, ⟨?_, ?_⟩, hdot_off⟩
  · intro i
    unfold padicDot
    have hrewrite : ∀ r : Fin d, τ i r * τ i r =
        (b : ℚ_[p]) ^ 2 + (if i = r then (a : ℚ_[p]) ^ 2 + 2 * (a : ℚ_[p]) * (b : ℚ_[p]) else 0) := by
      intro r
      dsimp only [τ]
      by_cases hir : i = r
      · subst hir; simp; ring
      · simp [hir]; ring
    simp_rw [hrewrite, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linear_combination ha_eqQ + hb_eq
  · intro i j hij
    rw [hdot_off i j hij, norm_pow, Padic.norm_p, inv_pow]

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

local instance instFactPrime3RegimeI : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5RegimeI : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Witness 1a: `3` orthonormal lines in `ℚ_[3]^3` (`γ = 0`). -/
example : ∃ τ : Fin 3 → Fin 3 → ℚ_[3], IsUnrestrictedEquiangular 0 τ :=
  regime1_sharp_orthonormal 3 3

/-- Witness 1b: `4` Hensel-lifted lines in `ℚ_[5]^4` achieving `n = d = 4` at `γ = 5^{-2}`. -/
example : ∃ τ : Fin 4 → Fin 4 → ℚ_[5],
    IsUnrestrictedEquiangular (((5 : ℝ) ^ 2)⁻¹) τ ∧
    ∀ i j, i ≠ j → padicDot (τ i) (τ j) = (5 : ℚ_[5]) ^ 2 :=
  regime1_sharp_positive_gamma 5 4 2 (by decide)

end Witnesses

end PadicEquiangular
