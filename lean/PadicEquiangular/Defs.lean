import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Core Definitions for $p$-Adic Equiangular Lines

Minimal, human-auditable definitions grounded directly in standard Mathlib types
(`ℚ_[p]`, `ℤ_[p]`, `ZMod p`, `Matrix`, `Fin d → ℚ_[p]`), containing zero proofs.
-/

namespace PadicEquiangular

open scoped BigOperators

/-- Standard symmetric inner product on `R^d` (`Fin d → R`). -/
def padicDot {R : Type*} [CommSemiring R] {d : ℕ} (x y : Fin d → R) : R :=
  ∑ r : Fin d, x r * y r

/-- Unrestricted $p$-adic $\gamma$-equiangular lines in `ℚ_[p]^d`:
unit self-inner products `⟨τ_i, τ_i⟩ = 1` and constant pairwise $p$-adic norm
`‖⟨τ_i, τ_j⟩‖ = γ` for `i ≠ j` (dropping Condition (iii) of Krishna, Def. 2.3). -/
def IsUnrestrictedEquiangular {p d n : ℕ} [Fact p.Prime] (γ : ℝ)
    (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  (∀ i : Fin n, padicDot (τ i) (τ i) = 1) ∧
  (∀ i j : Fin n, i ≠ j → ‖padicDot (τ i) (τ j)‖ = γ)

/-- Matrix of the $p$-adic frame operator `S_τ(x) = ∑ j, ⟨x, τ_j⟩ τ_j` in the
standard basis of `ℚ_[p]^d`. -/
noncomputable def frameMatrix {p d n : ℕ} [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p] :=
  fun a b => ∑ j : Fin n, τ j a * τ j b

/-- Condition (iii) of Krishna (2024, Def. 2.3): the frame operator `S_τ` is
similar over `ℚ_[p]` to a diagonal matrix `diag(λ_1, ..., λ_d)` whose eigenvalues
obey the $p$-adic Cauchy–Schwarz inequality `‖∑ λ_a‖^2 ≤ ‖d‖ · ‖∑ λ_a^2‖`. -/
def SatisfiesKrishnaCondIII {p d n : ℕ} [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  ∃ (P : Matrix (Fin d) (Fin d) ℚ_[p]) (lam : Fin d → ℚ_[p]),
    IsUnit P.det ∧
    P * frameMatrix τ = Matrix.diagonal lam * P ∧
    ‖∑ a : Fin d, lam a‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ a : Fin d, (lam a) ^ 2‖

/-- Full $p$-adic $\gamma$-equiangular lines in the sense of Krishna (2024, Def. 2.3). -/
def IsKrishnaEquiangular {p d n : ℕ} [Fact p.Prime] (γ : ℝ)
    (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  IsUnrestrictedEquiangular γ τ ∧ SatisfiesKrishnaCondIII τ

/-- Explicit algebraic rational circle map sending `t ∈ ℤ_[p]` to a unit vector in `ℚ_[p]^2`
with `u = p · t`: `((1 - u^2)/(1 + u^2), 2u/(1 + u^2))`. -/
noncomputable def rationalCircle (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) : Fin 2 → ℚ_[p] :=
  let u : ℚ_[p] := (p : ℚ_[p]) * (t : ℚ_[p])
  ![((1 - u ^ 2) / (1 + u ^ 2)), ((2 * u) / (1 + u ^ 2))]

/-- The all-ones-minus-identity matrix `J_n - I_n` over `ZMod p`. -/
def matJSubI (p n : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => if i = j then 0 else 1

/-- Harmonic quotient dimension `D_{d, p}`: `d` for `p = 2`, and
`C(d + p - 2, p - 1) - C(d + p - 4, p - 3)` for odd primes `p ≥ 3`. -/
def harmonicDim (d p : ℕ) : ℕ :=
  if p = 2 then d else (d + p - 2).choose (p - 1) - (d + p - 4).choose (p - 3)

/-- Sharp mod-`p` harmonic Hadamard-power Gerzon bound:
`D_{d,p} + 1` when `p ∣ D_{d,p}`, and `D_{d,p}` when `p ∤ D_{d,p}`. -/
def sharpModPBound (d p : ℕ) : ℕ :=
  if p ∣ harmonicDim d p then harmonicDim d p + 1 else harmonicDim d p

end PadicEquiangular
