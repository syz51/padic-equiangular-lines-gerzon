import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Elementary corollaries stated directly in basic Mathlib terms (explicit sums
`∑ r : Fin d, τ i r * τ j r` and `‖...‖` on `ℚ_[p]`, with zero custom wrappers)
so any reader can audit the headline mathematical claims in five minutes.
-/

namespace PadicEquiangular.Headline

open scoped BigOperators

/-- **Elementary Corollary 1 (Regime I, `γ < 1`):**
Any `n` vectors in `ℚ_[p]^d` with `∑ r, τ i r * τ i r = 1` and
`‖∑ r, τ i r * τ j r‖ < 1` (`i ≠ j`) satisfy `n ≤ d`. -/
theorem elementary_regime1_cap {p d n : ℕ} [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p])
    (hdiag : ∀ i : Fin n, ∑ r : Fin d, τ i r * τ i r = 1)
    (hoff : ∀ i j : Fin n, i ≠ j → ‖∑ r : Fin d, τ i r * τ j r‖ < 1) :
    n ≤ d :=
  (PadicEquiangular.regime1_gram_mod_p_identity_forces_le_dim τ hdiag hoff).2

/-- **Elementary Corollary 2 (Regime II, `γ = 1`):**
For every prime `p`, there is an explicit map `τ : ℤ_[p] → Fin 2 → ℚ_[p]` giving
`|ℤ_[p]| = 𝔠` pairwise non-proportional unit vectors with `‖⟨τ t, τ s⟩‖ = 1`. -/
theorem elementary_regime2_continuum (p : ℕ) [Fact p.Prime] :
    ∃ τ : ℤ_[p] → Fin 2 → ℚ_[p],
      (∀ t : ℤ_[p], ∑ r : Fin 2, τ t r * τ t r = 1) ∧
      (∀ t s : ℤ_[p], ‖∑ r : Fin 2, τ t r * τ s r‖ = 1) ∧
      (∀ t s : ℤ_[p], τ t = τ s ∨ τ t = -τ s → t = s) :=
  ⟨PadicEquiangular.rationalCircle p,
    PadicEquiangular.regime2_rationalCircle_equiangular_continuum p⟩

/-- **Elementary Corollary 3 (Regime III, `p = 3` Unconditional Gerzon Bound):**
For every `d ≥ 1` and `m ≥ 1`, any `n` unit vectors in `ℚ_[3]^d` with
`‖∑ r, τ i r * τ j r‖ = 3^m` (`i ≠ j`) obey `n ≤ d * (d + 1) / 2`. -/
theorem elementary_regime3_gerzon_p3 {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (τ : Fin n → Fin d → ℚ_[3])
    (hdiag : ∀ i : Fin n, ∑ r : Fin d, τ i r * τ i r = 1)
    (hoff : ∀ i j : Fin n, i ≠ j → ‖∑ r : Fin d, τ i r * τ j r‖ = (3 : ℝ) ^ m) :
    n ≤ d * (d + 1) / 2 :=
  PadicEquiangular.regime3_gerzon_p_eq_3 hd hm τ hdiag hoff

/-- **Elementary Corollary 4 (Regime III, Exact `d = 3` Maximum `n_max = p + 1`):**
For every odd prime `p ≥ 3`:
(a) every `p^m`-equiangular family (`m ≥ 1`) in `ℚ_[p]^3` obeys `n ≤ p + 1`; and
(b) `n = p + 1` is attained in `ℚ_[p]^3` at `γ = p^2`. -/
theorem elementary_regime3_dim3_exact_max (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ (n m : ℕ), 1 ≤ m → ∀ τ : Fin n → Fin 3 → ℚ_[p],
      (∀ i, ∑ r : Fin 3, τ i r * τ i r = 1) →
      (∀ i j, i ≠ j → ‖∑ r : Fin 3, τ i r * τ j r‖ = (p : ℝ) ^ m) →
      n ≤ p + 1) ∧
    (∃ τ : Fin (p + 1) → Fin 3 → ℚ_[p],
      (∀ i, ∑ r : Fin 3, τ i r * τ i r = 1) ∧
      (∀ i j, i ≠ j → ‖∑ r : Fin 3, τ i r * τ j r‖ = (p : ℝ) ^ 2)) :=
  ⟨fun _ _ hm τ hd ho => PadicEquiangular.regime3_dim3_odd_prime_bound hp2 hm τ ⟨hd, ho⟩,
   PadicEquiangular.regime3_dim3_sharp_all_odd_primes p 1 hp2 (le_refl 1)⟩

end PadicEquiangular.Headline
