import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Elementary corollaries stated directly in raw Mathlib types and explicit sums
(`∑ r : Fin d, τ i r * τ j r` and `‖...‖` on `ℚ_[p]`, with zero custom wrappers)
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
For every prime `p`, there is an explicit `ℤ_[p]`-indexed map `τ : ℤ_[p] → Fin 2 → ℚ_[p]`
giving pairwise non-proportional unit vectors with `‖⟨τ t, τ s⟩‖ = 1`
(hence a continuum of lines via the standard cardinality `|ℤ_[p]| = 𝔠`; see `lean/DEPARTURES.md`). -/
theorem elementary_regime2_continuum (p : ℕ) [Fact p.Prime] :
    ∃ τ : ℤ_[p] → Fin 2 → ℚ_[p],
      (∀ t : ℤ_[p], ∑ r : Fin 2, τ t r * τ t r = 1) ∧
      (∀ t s : ℤ_[p], ‖∑ r : Fin 2, τ t r * τ s r‖ = 1) ∧
      (∀ t s : ℤ_[p], τ t = τ s ∨ τ t = -τ s → t = s) :=
  ⟨PadicEquiangular.rationalCircle p,
    PadicEquiangular.regime2_rationalCircle_equiangular_continuum p⟩

/-- **Elementary Corollary 3 (Regime III, `p = 3` Unconditional Classical Gerzon Bound):**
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
(b) `n = p + 1` is attained in `ℚ_[p]^3` at `γ = p^2`
    (strictly exceeding the classical Gerzon bound `3 * 4 / 2 = 6` for every `p ≥ 7`). -/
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

/-- **Non-vacuous concrete witness (`p = 7, d = 3, n = 8 > 6`):**
There exist `8` unrestricted `49`-equiangular lines in `ℚ_[7]^3`, strictly exceeding
the classical Gerzon bound `d(d+1)/2 = 6`. -/
example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ τ : Fin 8 → Fin 3 → ℚ_[7],
      (∀ i, ∑ r : Fin 3, τ i r * τ i r = 1) ∧
      (∀ i j, i ≠ j → ‖∑ r : Fin 3, τ i r * τ j r‖ = (7 : ℝ) ^ 2) :=
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  (elementary_regime3_dim3_exact_max 7 (by decide)).2

end PadicEquiangular.Headline
