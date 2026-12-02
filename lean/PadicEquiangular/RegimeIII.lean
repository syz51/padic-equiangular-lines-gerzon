import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic
import PadicEquiangular.Defs
import PadicEquiangular.RegimeI
import PadicEquiangular.HarmonicModP

/-!
# Regime III ($\gamma > 1$): Universal Harmonic Hadamard-Power Gerzon Bound & Low-Dimensional Classification

Proves:
- `regime3_sharp_mod_p_gerzon_bound`: sharp mod-`p` harmonic Hadamard-power Gerzon bound
  `n ≤ sharpModPBound d p` for all primes `p ≥ 2`, `d ≥ 1`, `m ≥ 1`.
- `regime3_universal_padic_gerzon_bound`: uniform bound `n ≤ harmonicDim d p + 1`.
- `regime3_gerzon_p_eq_3`: unconditional classical Gerzon bound `n ≤ d(d+1)/2` at `p = 3`.
- `regime3_dim2_odd_prime_bound`, `regime3_dim2_p_mod4_eq3_impossible`, and
  `regime3_dim2_sharp_p_mod4_eq1`: complete classification in `ℚ_[p]^2` (`p` odd).
- `regime3_dim3_odd_prime_bound` and `regime3_dim3_sharp_all_odd_primes`: exact maximum
  `n_max(ℚ_[p]^3, γ > 1) = p + 1` for every odd prime `p`.
- `regime3_witness_q3_d3_n4` and `regime3_witness_q5_d3_n6`: explicit Hensel witnesses
  beating `n ≤ d` and violating Krishna Thm. 2.12's constant-square hypothesis.
-/

namespace PadicEquiangular

open scoped BigOperators

/-! ### PID Lattice Reduction Over $\mathbb{Z}_p$ -/

/-- **PID Lattice Reduction Lemma:** Given `n ≥ 1` unit vectors in `ℚ_[p]^d` with
`‖⟨τ_i, τ_j⟩‖ = p^m` (`m ≥ 1`, `i ≠ j`), the `ℤ_[p]`-span `L = ∑ ℤ_[p] τ_i` is free of
rank `1 ≤ r ≤ d`, and `p^m ⟨·, ·⟩` descends to a symmetric `ZMod p`-bilinear form `B` on
`F_p^r` admitting `n` isotropic pairwise non-orthogonal images `v_1, ..., v_n`. -/
lemma regime3_pid_lattice_reduction
    {p d n m : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (τ : Fin n → Fin d → ℚ_[p])
    (hdiag : ∀ i, padicDot (τ i) (τ i) = 1)
    (hoff : ∀ i j, i ≠ j → ‖padicDot (τ i) (τ j)‖ = (p : ℝ) ^ m) :
    ∃ (r : ℕ) (_hr1 : 1 ≤ r) (_hrd : r ≤ d)
      (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
      (v : Fin n → Fin r → ZMod p),
      (∀ x y, B x y = B y x) ∧
      (∀ i, B (v i) (v i) = 0) ∧
      (∀ i j, i ≠ j → B (v i) (v j) ≠ 0) := by
  have hp_prime : p.Prime := Fact.out
  let L : Submodule ℤ_[p] (Fin d → ℚ_[p]) := Submodule.span ℤ_[p] (Set.range τ)
  have : Module.Finite ℤ_[p] L := by
    rw [Module.finite_def, Submodule.fg_top]
    exact Submodule.fg_span (Set.finite_range τ)
  have : Module.IsTorsionFree ℤ_[p] L := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr (fun a x hax => ?_)
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      ext r
      have hr : (a : ℚ_[p]) * x.1 r = 0 := by
        have h1 := congrArg (fun z : L => z.1 r) hax
        simpa [Submodule.coe_smul, Pi.smul_apply, Subring.smul_def] using h1
      exact (mul_eq_zero.mp hr).resolve_left (PadicInt.coe_ne_zero.mpr ha)
  have : Module.Free ℤ_[p] L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] L
  let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] L)
  let eIdx : Module.Free.ChooseBasisIndex ℤ_[p] L ≃ Fin r := Fintype.equivFin _
  let bFin : Module.Basis (Fin r) ℤ_[p] L := b.reindex eIdx
  have hsmul_eq : ∀ (a : ℤ_[p]) (x : ℚ_[p]), a • x = (a : ℚ_[p]) * x := fun _ _ => rfl
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hreq : r = 0 := by omega
    let i0 : Fin n := ⟨0, hn⟩
    have hmem : τ i0 ∈ L := Submodule.subset_span ⟨i0, rfl⟩
    have h0 : (⟨τ i0, hmem⟩ : L) = 0 := by
      rw [← bFin.sum_repr ⟨τ i0, hmem⟩]
      have : IsEmpty (Fin r) := by rw [hreq]; infer_instance
      simp
    have hτ0 : τ i0 = 0 := congrArg Subtype.val h0
    have hdot := hdiag i0
    rw [hτ0] at hdot
    simp [padicDot] at hdot
  have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
  have hrd : r ≤ d := by
    have hliQ : LinearIndependent ℚ_[p] (fun a : Fin r => (bFin a : Fin d → ℚ_[p])) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      have hexK : ∀ a : Fin r, ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * c a‖ ≤ 1 := by
        intro a
        by_cases hca : c a = 0
        · exact ⟨0, by simp [hca]⟩
        · obtain ⟨k, hk⟩ := exists_nat_ge (max (- (c a).valuation) 0)
          refine ⟨k, ?_⟩
          rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hca]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
          have hcomb : ((p : ℝ)⁻¹) ^ k * (p : ℝ) ^ (-(c a).valuation) =
              (p : ℝ) ^ (-(k : ℤ) - (c a).valuation) := by
            rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by positivity)]
            ring_nf
          rw [hcomb]
          exact zpow_le_one_of_nonpos₀ hp1 (by omega)
      choose k_fn hk_fn using hexK
      let K : ℕ := Finset.univ.sup k_fn
      let cInt : Fin r → ℤ_[p] := fun a =>
        ⟨(p : ℚ_[p]) ^ K * c a, by
          have hk : k_fn a ≤ K := Finset.le_sup (f := k_fn) (Finset.mem_univ a)
          have hsplit : (p : ℚ_[p]) ^ K * c a = (p : ℚ_[p]) ^ (K - k_fn a) * ((p : ℚ_[p]) ^ (k_fn a) * c a) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
          rw [hsplit, norm_mul, norm_pow, Padic.norm_p]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
          have h1 : ((p : ℝ)⁻¹) ^ (K - k_fn a) ≤ 1 :=
            pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
          nlinarith [hk_fn a, norm_nonneg ((p : ℚ_[p]) ^ (k_fn a) * c a)]⟩
      have hcInt_sum : ∑ a : Fin r, cInt a • bFin a = 0 := by
        apply Subtype.ext
        ext idx
        have hidx : ∑ a : Fin r, c a * (bFin a : Fin d → ℚ_[p]) idx = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc idx
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          hsmul_eq, ZeroMemClass.coe_zero, Pi.zero_apply]
        calc ∑ a : Fin r, (cInt a : ℚ_[p]) * (bFin a : Fin d → ℚ_[p]) idx
            = (p : ℚ_[p]) ^ K * ∑ a : Fin r, c a * (bFin a : Fin d → ℚ_[p]) idx := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => by dsimp only [cInt]; ring)
          _ = 0 := by rw [hidx, mul_zero]
      have hli_b := Fintype.linearIndependent_iff.mp bFin.linearIndependent cInt hcInt_sum
      obtain ⟨a0, ha0⟩ := hne
      have hca0 : (cInt a0 : ℚ_[p]) = 0 := by rw [hli_b a0]; rfl
      have hpK_ne : (p : ℚ_[p]) ^ K ≠ 0 := pow_ne_zero K (by exact_mod_cast hp_prime.ne_zero)
      exact ha0 ((mul_eq_zero.mp hca0).resolve_left hpK_ne)
    have hcard := hliQ.fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  have hBm_int : ∀ x y : L, ‖(p : ℚ_[p]) ^ m * padicDot x.1 y.1‖ ≤ 1 := by
    have hgen : ∀ i j : Fin n, ‖(p : ℚ_[p]) ^ m * padicDot (τ i) (τ j)‖ ≤ 1 := by
      intro i j
      rw [norm_mul, norm_pow, Padic.norm_p]
      by_cases hij : i = j
      · subst hij
        rw [hdiag i, norm_one, mul_one]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_lt.le))
      · have hpm_ne : ((p : ℝ) ^ m) ≠ 0 := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          positivity
        rw [hoff i j hij, inv_pow, inv_mul_cancel₀ hpm_ne]
    have hleft : ∀ x : L, ∀ j : Fin n, ‖(p : ℚ_[p]) ^ m * padicDot x.1 (τ j)‖ ≤ 1 := by
      intro ⟨x, hx⟩ j
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact hgen i j
      · simp [padicDot]
      · intro u v _ _ hu hv
        have hadd : (p : ℚ_[p]) ^ m * padicDot (u + v) (τ j) =
            (p : ℚ_[p]) ^ m * padicDot u (τ j) + (p : ℚ_[p]) ^ m * padicDot v (τ j) := by
          unfold padicDot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        rw [hadd]
        exact le_trans (Padic.nonarchimedean _ _) (max_le hu hv)
      · intro a u _ hu
        have hsmul : (p : ℚ_[p]) ^ m * padicDot (a • u) (τ j) =
            (a : ℚ_[p]) * ((p : ℚ_[p]) ^ m * padicDot u (τ j)) := by
          unfold padicDot
          simp only [Pi.smul_apply, hsmul_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun idx _ => by ring)
        rw [hsmul, norm_mul]
        exact mul_le_one₀ a.2 (norm_nonneg _) hu
    intro x ⟨y, hy⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩; exact hleft x j
    · simp [padicDot]
    · intro u v _ _ hu hv
      have hadd : (p : ℚ_[p]) ^ m * padicDot x.1 (u + v) =
          (p : ℚ_[p]) ^ m * padicDot x.1 u + (p : ℚ_[p]) ^ m * padicDot x.1 v := by
        unfold padicDot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hadd]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hu hv)
    · intro a u _ hu
      have hsmul : (p : ℚ_[p]) ^ m * padicDot x.1 (a • u) =
          (a : ℚ_[p]) * ((p : ℚ_[p]) ^ m * padicDot x.1 u) := by
        unfold padicDot
        simp only [Pi.smul_apply, hsmul_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun idx _ => by ring)
      rw [hsmul, norm_mul]
      exact mul_le_one₀ a.2 (norm_nonneg _) hu
  let Gbasis : Matrix (Fin r) (Fin r) (ZMod p) := fun a b =>
    PadicInt.toZMod ⟨(p : ℚ_[p]) ^ m * padicDot (bFin a).1 (bFin b).1, hBm_int (bFin a) (bFin b)⟩
  let B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p :=
    Matrix.toBilin' Gbasis
  have hB_symm : ∀ x y, B x y = B y x := by
    intro x y
    simp only [B, Matrix.toBilin'_apply']
    have hGsym : ∀ a b, Gbasis a b = Gbasis b a := by
      intro a b
      dsimp only [Gbasis]
      have heq : (⟨(p : ℚ_[p]) ^ m * padicDot (bFin a).1 (bFin b).1, hBm_int (bFin a) (bFin b)⟩ : ℤ_[p]) =
          ⟨(p : ℚ_[p]) ^ m * padicDot (bFin b).1 (bFin a).1, hBm_int (bFin b) (bFin a)⟩ := by
        apply Subtype.ext; dsimp; rw [padicDot_comm]
      rw [heq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hGsym a b]; ring))
  let v : Fin n → Fin r → ZMod p := fun i a =>
    PadicInt.toZMod (bFin.repr ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩ a)
  have hB_eval : ∀ i j, B (v i) (v j) =
      PadicInt.toZMod ⟨(p : ℚ_[p]) ^ m * padicDot (τ i) (τ j),
        hBm_int ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨τ j, Submodule.subset_span ⟨j, rfl⟩⟩⟩ := by
    intro i j
    let ci := bFin.repr ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩
    let cj := bFin.repr ⟨τ j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hτi : τ i = ∑ a : Fin r, ci a • (bFin a).1 := by
      have h1 : (∑ a : Fin r, ci a • bFin a).1 = τ i :=
        congrArg Subtype.val (bFin.sum_repr ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩)
      rw [Submodule.coe_sum] at h1
      simpa [Submodule.coe_smul] using h1.symm
    have hτj : τ j = ∑ b : Fin r, cj b • (bFin b).1 := by
      have h1 : (∑ b : Fin r, cj b • bFin b).1 = τ j :=
        congrArg Subtype.val (bFin.sum_repr ⟨τ j, Submodule.subset_span ⟨j, rfl⟩⟩)
      rw [Submodule.coe_sum] at h1
      simpa [Submodule.coe_smul] using h1.symm
    have hdot_exp : (p : ℚ_[p]) ^ m * padicDot (τ i) (τ j) =
        ∑ a : Fin r, ∑ b : Fin r,
          (ci a : ℚ_[p]) * (cj b : ℚ_[p]) * ((p : ℚ_[p]) ^ m * padicDot (bFin a).1 (bFin b).1) := by
      conv_lhs => rw [hτi, hτj]
      unfold padicDot
      calc (p : ℚ_[p]) ^ m * ∑ idx : Fin d, (∑ a : Fin r, ci a • (bFin a).1) idx *
              (∑ b : Fin r, cj b • (bFin b).1) idx
          = ∑ idx : Fin d, ∑ a : Fin r, ∑ b : Fin r,
              (ci a : ℚ_[p]) * (cj b : ℚ_[p]) * ((p : ℚ_[p]) ^ m * ((bFin a).1 idx * (bFin b).1 idx)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun idx _ => ?_)
            simp only [Finset.sum_apply, Pi.smul_apply, hsmul_eq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
        _ = ∑ a : Fin r, ∑ idx : Fin d, ∑ b : Fin r,
              (ci a : ℚ_[p]) * (cj b : ℚ_[p]) * ((p : ℚ_[p]) ^ m * ((bFin a).1 idx * (bFin b).1 idx)) :=
            Finset.sum_comm
        _ = ∑ a : Fin r, ∑ b : Fin r, ∑ idx : Fin d,
              (ci a : ℚ_[p]) * (cj b : ℚ_[p]) * ((p : ℚ_[p]) ^ m * ((bFin a).1 idx * (bFin b).1 idx)) :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ a : Fin r, ∑ b : Fin r,
              (ci a : ℚ_[p]) * (cj b : ℚ_[p]) * ((p : ℚ_[p]) ^ m * ∑ idx : Fin d, (bFin a).1 idx * (bFin b).1 idx) := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [Finset.mul_sum, Finset.mul_sum]
    have hint_eq : (⟨(p : ℚ_[p]) ^ m * padicDot (τ i) (τ j),
        hBm_int ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨τ j, Submodule.subset_span ⟨j, rfl⟩⟩⟩ : ℤ_[p]) =
        ∑ a : Fin r, ∑ b : Fin r,
          ci a * cj b * ⟨(p : ℚ_[p]) ^ m * padicDot (bFin a).1 (bFin b).1, hBm_int (bFin a) (bFin b)⟩ := by
      apply Subtype.ext
      simp only [PadicInt.coe_sum]
      exact hdot_exp
    rw [hint_eq, map_sum]
    simp only [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hmul : ∀ x y z : ℤ_[p],
        PadicInt.toZMod x * (PadicInt.toZMod z * PadicInt.toZMod y) =
        PadicInt.toZMod (x * y * z) := fun x y z => by
      rw [map_mul, map_mul]; ring
    exact hmul (ci a) (cj b) ⟨(p : ℚ_[p]) ^ m * padicDot (bFin a).1 (bFin b).1, hBm_int (bFin a) (bFin b)⟩
  have hiso : ∀ i, B (v i) (v i) = 0 := by
    intro i
    rw [hB_eval i i]
    let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * padicDot (τ i) (τ i),
      hBm_int ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩⟩
    change PadicInt.toZMod z = 0
    have hlt : ‖z‖ < 1 := by
      change ‖(p : ℚ_[p]) ^ m * padicDot (τ i) (τ i)‖ < 1
      rw [hdiag i, mul_one, norm_pow, Padic.norm_p]
      exact pow_lt_one₀ (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)) (by omega)
    have hdvd := (PadicInt.norm_lt_one_iff_dvd z).mp hlt
    have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  have hoff_zmod : ∀ i j, i ≠ j → B (v i) (v j) ≠ 0 := by
    intro i j hij h0
    rw [hB_eval i j] at h0
    let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * padicDot (τ i) (τ j),
      hBm_int ⟨τ i, Submodule.subset_span ⟨i, rfl⟩⟩ ⟨τ j, Submodule.subset_span ⟨j, rfl⟩⟩⟩
    change PadicInt.toZMod z = 0 at h0
    have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact h0
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd] at hmem
    change ‖(p : ℚ_[p]) ^ m * padicDot (τ i) (τ j)‖ < 1 at hmem
    have hpm_ne : ((p : ℝ) ^ m) ≠ 0 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      positivity
    rw [norm_mul, norm_pow, Padic.norm_p, hoff i j hij, inv_pow, inv_mul_cancel₀ hpm_ne] at hmem
    exact lt_irrefl 1 hmem
  exact ⟨r, hr1, hrd, B, v, hB_symm, hiso, hoff_zmod⟩

/-! ### Universal & Sharp Mod-$p$ Harmonic Hadamard-Power Gerzon Bounds -/

/-- **Theorem 3a (Sharp Mod-$p$ Harmonic Hadamard-Power Gerzon Bound over `ℚ_[p]^d`).**
For every prime `p ≥ 2`, dimension `d ≥ 1`, and exponent `m ≥ 1`, any unrestricted
`p`-adic `p^m`-equiangular family in `ℚ_[p]^d` satisfies `n ≤ sharpModPBound d p`, i.e.,
`n ≤ D_{d,p} + 1` if `p ∣ D_{d,p}` and `n ≤ D_{d,p}` if `p ∤ D_{d,p}`. -/
theorem regime3_sharp_mod_p_gerzon_bound
    {p d n m : ℕ} [Fact p.Prime] (_hd : 1 ≤ d) (hm : 1 ≤ m)
    (τ : Fin n → Fin d → ℚ_[p])
    (hτ : IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ) :
    n ≤ sharpModPBound d p := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  obtain ⟨r, hr1, hrd, B, v, hB_symm, hiso, hoff_zmod⟩ :=
    regime3_pid_lattice_reduction (Nat.pos_of_ne_zero hn0) hm τ hτ.1 hτ.2
  have h1 := harmonic_quotient_sharp_bound_zmod hr1 B hB_symm v hiso hoff_zmod
  exact h1.trans (sharpModPBound_mono hr1 hrd)

/-- **Theorem 3b (Uniform Harmonic Hadamard-Power Gerzon Bound over `ℚ_[p]^d`).** -/
theorem regime3_universal_padic_gerzon_bound
    {p d n m : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m)
    (τ : Fin n → Fin d → ℚ_[p])
    (hτ : IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ) :
    if p = 2 then n ≤ d + 1
    else n ≤ (d + p - 2).choose (p - 1) - (d + p - 4).choose (p - 3) + 1 := by
  have h := regime3_sharp_mod_p_gerzon_bound hd hm τ hτ
  unfold sharpModPBound harmonicDim at h
  split_ifs at h ⊢ <;> omega

/-- **Corollary (Unconditional Classical Gerzon Bound at `p = 3`).**
At `p = 3`, every unrestricted `3^m`-equiangular family (`m ≥ 1`) in `ℚ_[3]^d` obeys
`n ≤ d(d+1)/2` with ZERO Condition (iii) and ZERO constant-square hypothesis (`⟨τ_j, τ_k⟩^2 = b`). -/
theorem regime3_gerzon_p_eq_3 {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (τ : Fin n → Fin d → ℚ_[3])
    (hdiag : ∀ i, padicDot (τ i) (τ i) = 1)
    (hoff : ∀ i j, i ≠ j → ‖padicDot (τ i) (τ j)‖ = (3 : ℝ) ^ m) :
    n ≤ d * (d + 1) / 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := regime3_universal_padic_gerzon_bound (p := 3) hd hm τ ⟨hdiag, hoff⟩
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h
  have hchoose : (d + 3 - 2).choose (3 - 1) - (d + 3 - 4).choose (3 - 3) + 1 = d * (d + 1) / 2 := by
    have h1 : (d + 3 - 2).choose 2 = (d + 1) * d / 2 := by
      rw [show d + 3 - 2 = d + 1 by omega, Nat.choose_two_right]; simp
    have h0 : (d + 3 - 4).choose 0 = 1 := Nat.choose_zero_right _
    have hpos : 1 ≤ (d + 1) * d / 2 := Nat.div_pos (by nlinarith) (by decide)
    rw [show 3 - 1 = 2 by decide, show 3 - 3 = 0 by decide, h1, h0, Nat.sub_add_cancel hpos, mul_comm]
  omega

/-! ### Complete Classification in Dimension `d = 2` (Odd Primes) -/

/-- **Theorem 4a (Dimension `d = 2` Upper Bound):**
For every odd prime `p` and `m ≥ 1`, any `p^m`-equiangular family in `ℚ_[p]^2` satisfies `n ≤ 2`. -/
theorem regime3_dim2_odd_prime_bound {p n m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (τ : Fin n → Fin 2 → ℚ_[p])
    (hτ : IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ) :
    n ≤ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have h := regime3_sharp_mod_p_gerzon_bound (by decide : 1 ≤ 2) hm τ hτ
  have hD : harmonicDim 2 p = 2 := by
    unfold harmonicDim
    simp only [hp2, ↓reduceIte]
    have h1 : (2 + p - 2).choose (p - 1) = p := by
      rw [show 2 + p - 2 = p by omega, ← Nat.choose_symm (by omega : p - 1 ≤ p),
        show p - (p - 1) = 1 by omega, Nat.choose_one_right]
    have h2 : (2 + p - 4).choose (p - 3) = p - 2 := by
      rw [show 2 + p - 4 = p - 2 by omega, ← Nat.choose_symm (by omega : p - 3 ≤ p - 2),
        show p - 2 - (p - 3) = 1 by omega, Nat.choose_one_right]
    rw [h1, h2]; omega
  have hndvd : ¬ (p ∣ 2) := by
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  unfold sharpModPBound at h
  rw [hD, if_neg hndvd] at h
  exact h

/-- **Theorem 4b (Dimension `d = 2`, `p ≡ 3 (mod 4)` Empty Regime III):**
When `p % 4 = 3`, `-1` is a non-square in `F_p`, so every unit vector `x^2 + y^2 = 1` in `ℚ_[p]^2`
lies in `ℤ_[p]^2`; hence no `2` lines can have `‖⟨τ_0, τ_1⟩‖ > 1` (`n ≤ 1`). -/
theorem regime3_dim2_p_mod4_eq3_impossible {p n m : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hm : 1 ≤ m)
    (τ : Fin n → Fin 2 → ℚ_[p])
    (hτ : IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ) :
    n ≤ 1 := by
  have hp_prime : p.Prime := Fact.out
  have hunit_int : ∀ x y : ℚ_[p], x ^ 2 + y ^ 2 = 1 → ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    intro x y hxy
    by_contra hnot
    have hmax : 1 < max ‖x‖ ‖y‖ := by
      rcases not_and_or.mp hnot with hx | hy
      · exact lt_of_lt_of_le (not_le.mp hx) (le_max_left _ _)
      · exact lt_of_lt_of_le (not_le.mp hy) (le_max_right _ _)
    -- Without loss of generality let M be the larger of x, y in norm.
    have haux : ∀ u v : ℚ_[p], u ^ 2 + v ^ 2 = 1 → 1 < ‖u‖ → ‖v‖ ≤ ‖u‖ → False := by
      intro u v huv hu1 hvu
      have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; linarith
      let w : ℚ_[p] := v / u
      have hw_le : ‖w‖ ≤ 1 := by
        rw [norm_div]; exact (div_le_one (by linarith)).mpr hvu
      have h1w : 1 + w ^ 2 = (u ^ 2)⁻¹ := by
        dsimp only [w]; field_simp [hu0]; linear_combination huv
      have h1w_lt : ‖1 + w ^ 2‖ < 1 := by
        rw [h1w, norm_inv, norm_pow]
        have hu2 : 1 < ‖u‖ ^ 2 := by nlinarith
        exact inv_lt_one_of_one_lt₀ hu2
      let wInt : ℤ_[p] := ⟨w, hw_le⟩
      let z : ℤ_[p] := 1 + wInt ^ 2
      have hz_lt : ‖z‖ < 1 := h1w_lt
      have hdvd := (PadicInt.norm_lt_one_iff_dvd z).mp hz_lt
      have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
      rw [← PadicInt.ker_toZMod] at hmem
      have hsq_neg1 : (PadicInt.toZMod wInt) ^ 2 = (-1 : ZMod p) := by
        have h0 : (1 : ZMod p) + (PadicInt.toZMod wInt) ^ 2 = 0 := by
          simpa [z, map_add, map_pow, map_one] using hmem
        exact eq_neg_of_add_eq_zero_right h0
      have hisSq : IsSquare (-1 : ZMod p) := ⟨PadicInt.toZMod wInt, by rw [← sq, hsq_neg1]⟩
      have hmod := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨PadicInt.toZMod wInt, by
        rw [← sq]; exact hsq_neg1.symm⟩
      exact hmod hp4
    rcases le_total ‖y‖ ‖x‖ with hyx | hxy_le
    · exact haux x y hxy (by rwa [max_eq_left hyx] at hmax) hyx
    · exact haux y x (by linear_combination hxy) (by rwa [max_eq_right hxy_le] at hmax) hxy_le
  by_contra hn2
  push Not at hn2
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have h0 := hunit_int (τ i0 0) (τ i0 1) (by
    have h := hτ.1 i0; simp only [padicDot, Fin.sum_univ_two] at h; linear_combination h)
  have h1 := hunit_int (τ i1 0) (τ i1 1) (by
    have h := hτ.1 i1; simp only [padicDot, Fin.sum_univ_two] at h; linear_combination h)
  have hdot_le : ‖padicDot (τ i0) (τ i1)‖ ≤ 1 := by
    simp only [padicDot, Fin.sum_univ_two]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_one₀ h0.1 (norm_nonneg _) h1.1
    · rw [norm_mul]; exact mul_le_one₀ h0.2 (norm_nonneg _) h1.2
  have hdot_eq := hτ.2 i0 i1 h01
  rw [hdot_eq] at hdot_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hgt : (1 : ℝ) < (p : ℝ) ^ m := one_lt_pow₀ hp_gt1 (by omega)
  linarith

/-- **Theorem 4c (Dimension `d = 2`, `p ≡ 1 (mod 4)` Sharpness `n = 2`):**
For every prime `p ≡ 1 (mod 4)` and every `m ≥ 1`, there exist `2` lines in `ℚ_[p]^2`
with `⟨τ_i, τ_i⟩ = 1` and `‖⟨τ_0, τ_1⟩‖ = p^m`. -/
theorem regime3_dim2_sharp_p_mod4_eq1 {p m : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hm : 1 ≤ m) :
    ∃ τ : Fin 2 → Fin 2 → ℚ_[p], IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ ((p : ℤ) ∣ 2) := by
      intro hd
      have hdN : p ∣ 2 := Int.ofNat_dvd.mp hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdN
      have hge := hp_prime.two_le; omega
    simpa using padic_norm_int_eq_one_of_not_dvd (p := p) 2 hndvd
  -- Since p ≡ 1 (mod 4), ∃ r ∈ ZMod p with r^2 = -1; lift to u ∈ ℤ_[p] with u^2 = p^(2m) - 1!
  obtain ⟨r0, hr0⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  let rZ : ℤ_[p] := (r0.val : ℤ_[p])
  have hrZ_mod : PadicInt.toZMod rZ = r0 := by simp [rZ]
  have hrZ_ne0 : r0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr0; exact one_ne_zero (neg_eq_zero.mp hr0)
  have hrad_mod : PadicInt.toZMod (rZ ^ 2 - ((p : ℤ_[p]) ^ (2 * m) - 1)) = 0 := by
    simp only [map_sub, map_pow, hrZ_mod, map_one]
    have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp
    rw [hp0, zero_pow (by omega), zero_sub, sub_neg_eq_add, sq, ← hr0, neg_add_cancel]
  have hF_lt : ‖rZ ^ 2 - ((p : ℤ_[p]) ^ (2 * m) - 1)‖ < 1 := by
    have hmem : rZ ^ 2 - ((p : ℤ_[p]) ^ (2 * m) - 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact hrad_mod
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr hmem
  have hrZ_norm : ‖rZ‖ = 1 := by
    have hnot : ¬ ‖rZ‖ < 1 := by
      intro hlt
      have hdvd := (PadicInt.norm_lt_one_iff_dvd rZ).mp hlt
      have hmem : rZ ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
      rw [← PadicInt.ker_toZMod] at hmem
      change PadicInt.toZMod rZ = 0 at hmem
      rw [hrZ_mod] at hmem; exact hrZ_ne0 hmem
    exact le_antisymm rZ.2 (not_lt.mp hnot)
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C ((p : ℤ_[p]) ^ (2 * m) - 1)
  have hcond : ‖Polynomial.aeval rZ F‖ < ‖Polynomial.aeval rZ F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval rZ F = rZ ^ 2 - ((p : ℤ_[p]) ^ (2 * m) - 1) := by simp [F]
    have hFda : Polynomial.aeval rZ F.derivative = 2 * rZ := by
      have hd : F.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X := by
        dsimp only [F]
        rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X_pow]
        simp
      rw [hd]; simp
    rw [hFa, hFda]
    have hd_norm : ‖(2 : ℤ_[p]) * rZ‖ = 1 := by
      change ‖(((2 : ℤ_[p]) * rZ : ℤ_[p]) : ℚ_[p])‖ = 1
      rw [PadicInt.coe_mul, show ((2 : ℤ_[p]) : ℚ_[p]) = 2 by norm_cast, norm_mul, h2_norm, one_mul]
      exact hrZ_norm
    rw [hd_norm, one_pow]; exact hF_lt
  obtain ⟨u, hu_root, -, -, -⟩ := hensels_lemma hcond
  have hu_sq : (u : ℚ_[p]) ^ 2 = (p : ℚ_[p]) ^ (2 * m) - 1 := by
    have h1 := sub_eq_zero.mp (by simpa [F] using hu_root)
    simpa using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h1
  let invPm : ℚ_[p] := ((p : ℚ_[p]) ^ m)⁻¹
  let τ : Fin 2 → Fin 2 → ℚ_[p] := fun i => if i.val = 0 then ![1, 0] else ![invPm, invPm * (u : ℚ_[p])]
  have hpne : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hp_prime.ne_zero)
  refine ⟨τ, ?_, ?_⟩
  · intro i; fin_cases i
    · simp [τ, padicDot, Fin.sum_univ_two]
    · simp only [τ, padicDot, Fin.sum_univ_two]
      change invPm * invPm + invPm * (u : ℚ_[p]) * (invPm * (u : ℚ_[p])) = 1
      have h1 : invPm * invPm + invPm * (u : ℚ_[p]) * (invPm * (u : ℚ_[p])) =
          invPm ^ 2 * (1 + (u : ℚ_[p]) ^ 2) := by ring
      rw [h1, hu_sq]
      dsimp only [invPm]
      have h2m : (p : ℚ_[p]) ^ (2 * m) = ((p : ℚ_[p]) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [show 1 + ((p : ℚ_[p]) ^ (2 * m) - 1) = ((p : ℚ_[p]) ^ m) ^ 2 by rw [h2m]; ring]
      field_simp [hpne]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hdot : padicDot (τ ⟨0, by decide⟩) (τ ⟨1, by decide⟩) = invPm := by
        simp [τ, padicDot, Fin.sum_univ_two]
      rw [hdot]; dsimp only [invPm]
      rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    · have hdot : padicDot (τ ⟨1, by decide⟩) (τ ⟨0, by decide⟩) = invPm := by
        simp [τ, padicDot, Fin.sum_univ_two]
      rw [hdot]; dsimp only [invPm]
      rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    · exact absurd rfl hij

/-! ### Exact Maximum `n_max(ℚ_[p]^3, γ > 1) = p + 1` for Every Odd Prime `p` -/

/-- **Theorem 4d (Dimension `d = 3` Sharp Upper Bound `n ≤ p + 1`, All Odd Primes `p`).** -/
theorem regime3_dim3_odd_prime_bound {p n m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (τ : Fin n → Fin 3 → ℚ_[p])
    (hτ : IsUnrestrictedEquiangular ((p : ℝ) ^ m) τ) :
    n ≤ p + 1 := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  obtain ⟨r, hr1, hrd, B, v, hB_symm, hiso, hoff_zmod⟩ :=
    regime3_pid_lattice_reduction (Nat.pos_of_ne_zero hn0) hm τ hτ.1 hτ.2
  exact conic_bound_dim3_zmod hp2 hr1 hrd B hB_symm v hiso hoff_zmod

private def vec3 {K : Type*} (a b c : K) : Fin 3 → K
  | 0 => a
  | 1 => b
  | 2 => c

private lemma padicDot_vec3 {p : ℕ} [Fact p.Prime] (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ_[p]) :
    padicDot (vec3 a₁ b₁ c₁) (vec3 a₂ b₂ c₂) = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp only [padicDot, Fin.sum_univ_three, vec3]

/-- Helper: every odd prime `p` has `a, b ∈ ZMod p` with `a^2 + b^2 + 1 = 0` (pigeonhole). -/
lemma exists_sq_add_sq_eq_neg_one_zmod (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 + 1 = 0 := by
  have hp_prime : p.Prime := Fact.out
  let S1 : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let S2 : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => -1 - y ^ 2)
  have hcard_sq : 2 * S1.card ≥ p + 1 := by
    have hfib : ∀ s ∈ S1, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤ 2 := by
      intro s _
      by_cases hs : ∃ x0 : ZMod p, x0 ^ 2 = s
      · rcases hs with ⟨x0, hx0⟩
        have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) ⊆ ({x0, -x0} : Finset (ZMod p)) := by
          intro x hx
          have hx2 : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2.trans hx0.symm
          have hfac : (x - x0) * (x + x0) = 0 := by linear_combination hx2
          rcases mul_eq_zero.mp hfac with h1 | h2
          · simp [sub_eq_zero.mp h1]
          · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · push Not at hs
        have hemp : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) = ∅ := by
          ext x; simp [hs x]
        rw [hemp]; simp
    have h0fib : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p))).card = 1 := by
      have heq : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p)) = {0} := by
        ext x; simp
      rw [heq]; simp
    have h0mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have htot : (Finset.univ : Finset (ZMod p)).card =
        ∑ s ∈ S1, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card := by
      rw [Finset.card_eq_sum_card_image (f := fun x : ZMod p => x ^ 2)]
    rw [Finset.card_univ, ZMod.card p, ← Finset.add_sum_erase _ _ h0mem, h0fib] at htot
    have hsum_le : ∑ s ∈ S1.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤
        2 * (S1.card - 1) := by
      calc ∑ s ∈ S1.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card
          ≤ ∑ _s ∈ S1.erase 0, 2 := Finset.sum_le_sum (fun s hs => hfib s (Finset.mem_of_mem_erase hs))
        _ = (S1.erase 0).card * 2 := by simp
        _ = 2 * (S1.card - 1) := by rw [Finset.card_erase_of_mem h0mem, mul_comm]
    have hpos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  have hS2_eq : S2.card = S1.card := by
    have heq : S2 = S1.image (fun t => -1 - t) := by
      ext z; simp [S1, S2]
    rw [heq]
    refine Finset.card_image_of_injective S1 (fun x y h => by linear_combination -h)
  have hnonempty : (S1 ∩ S2).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint hdisj
    have hle : (S1 ∪ S2).card ≤ p := by
      calc (S1 ∪ S2).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = p := by rw [Finset.card_univ, ZMod.card p]
    omega
  rcases hnonempty with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨b, _, hb⟩
  exact ⟨a, b, by linear_combination -hb⟩

/-- Helper: lift a single coordinate of an isotropic nonzero vector `v ∈ ℤ_[p]^3` (`p` odd)
via Hensel's lemma to `w ≡ v (mod p)` with `⟨w, w⟩ = p^(2k)`. -/
private lemma hensel_lift_conic_point {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (x y z : ℤ_[p])
    (hiso : PadicInt.toZMod (x ^ 2 + y ^ 2 + z ^ 2) = 0)
    (hne : PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0) :
    ∃ x' y' z' : ℤ_[p],
      PadicInt.toZMod x' = PadicInt.toZMod x ∧
      PadicInt.toZMod y' = PadicInt.toZMod y ∧
      PadicInt.toZMod z' = PadicInt.toZMod z ∧
      x' ^ 2 + y' ^ 2 + z' ^ 2 = (p : ℤ_[p]) ^ (2 * k) := by
  have hp_prime : p.Prime := Fact.out
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ ((p : ℤ) ∣ 2) := by
      intro hd
      have hdN : p ∣ 2 := Int.ofNat_dvd.mp hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdN
      have hge := hp_prime.two_le; omega
    simpa using padic_norm_int_eq_one_of_not_dvd (p := p) 2 hndvd
  -- Generic 1-coordinate Hensel lift: given u0, c with toZMod (u0^2 + c) = 0 and toZMod u0 ≠ 0,
  -- lifts to u ≡ u0 (mod p) with u^2 + c = p^(2k).
  have hlift1 : ∀ u0 c : ℤ_[p],
      PadicInt.toZMod (u0 ^ 2 + c) = 0 → PadicInt.toZMod u0 ≠ 0 →
      ∃ u : ℤ_[p], PadicInt.toZMod u = PadicInt.toZMod u0 ∧ u ^ 2 + c = (p : ℤ_[p]) ^ (2 * k) := by
    intro u0 c h0 hu0
    have hu0_norm : ‖u0‖ = 1 := by
      have hnot : ¬ ‖u0‖ < 1 := by
        intro hlt
        have hdvd := (PadicInt.norm_lt_one_iff_dvd u0).mp hlt
        have hmem : u0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
          rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
        rw [← PadicInt.ker_toZMod] at hmem
        exact hu0 hmem
      exact le_antisymm u0.2 (not_lt.mp hnot)
    let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C (c - (p : ℤ_[p]) ^ (2 * k))
    have hFa_mod : PadicInt.toZMod (Polynomial.aeval u0 F) = 0 := by
      simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_sub,
        Algebra.algebraMap_self, RingHom.id_apply]
      have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp
      have h1 : PadicInt.toZMod u0 ^ 2 + PadicInt.toZMod c = 0 := by simpa using h0
      rw [hp0, zero_pow (by omega), sub_zero]
      exact h1
    have hFa_lt : ‖Polynomial.aeval u0 F‖ < 1 := by
      have hmem : Polynomial.aeval u0 F ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod]; exact hFa_mod
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      exact (PadicInt.norm_lt_one_iff_dvd _).mpr hmem
    have hFda_norm : ‖Polynomial.aeval u0 F.derivative‖ = 1 := by
      have hd : F.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X := by
        dsimp only [F]
        rw [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X_pow]
        simp
      rw [hd]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      change ‖(((2 : ℤ_[p]) * u0 : ℤ_[p]) : ℚ_[p])‖ = 1
      rw [PadicInt.coe_mul, show ((2 : ℤ_[p]) : ℚ_[p]) = 2 by norm_cast, norm_mul, h2_norm, one_mul]
      exact hu0_norm
    have hcond : ‖Polynomial.aeval u0 F‖ < ‖Polynomial.aeval u0 F.derivative‖ ^ 2 := by
      rw [hFda_norm, one_pow]; exact hFa_lt
    obtain ⟨u, hu_root, hu_close, -, -⟩ := hensels_lemma hcond
    refine ⟨u, ?_, ?_⟩
    · have hlt : ‖u - u0‖ < 1 := by
        rw [hFda_norm] at hu_close
        exact lt_of_lt_of_le hu_close (by norm_num)
      have hdvd := (PadicInt.norm_lt_one_iff_dvd (u - u0)).mp hlt
      have hmem : u - u0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
      rw [← PadicInt.ker_toZMod] at hmem
      have hsub0 : PadicInt.toZMod u - PadicInt.toZMod u0 = 0 := by simpa [map_sub] using hmem
      exact sub_eq_zero.mp hsub0
    · have h0' : u ^ 2 + (c - (p : ℤ_[p]) ^ (2 * k)) = 0 := by simpa [F] using hu_root
      linear_combination h0'
  rcases hne with hx | hy | hz
  · obtain ⟨x', hx'mod, hx'eq⟩ := hlift1 x (y ^ 2 + z ^ 2) (by simpa [add_assoc] using hiso) hx
    exact ⟨x', y, z, hx'mod, rfl, rfl, by linear_combination hx'eq⟩
  · obtain ⟨y', hy'mod, hy'eq⟩ := hlift1 y (x ^ 2 + z ^ 2) (by
      have : y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
      rw [this]; exact hiso) hy
    exact ⟨x, y', z, rfl, hy'mod, rfl, by linear_combination hy'eq⟩
  · obtain ⟨z', hz'mod, hz'eq⟩ := hlift1 z (x ^ 2 + y ^ 2) (by
      have : z ^ 2 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
      rw [this]; exact hiso) hz
    exact ⟨x, y, z', rfl, rfl, hz'mod, by linear_combination hz'eq⟩

/-- **Theorem 4e (Exact Sharpness `n = p + 1` in `ℚ_[p]^3` for Every Odd Prime `p` and `γ = p^(2k)`):**
For every odd prime `p ≥ 3` and every `k ≥ 1`, stereographic parametrization of the
nondegenerate conic `x^2 + y^2 + z^2 = 0` over `F_p` lifted via Hensel's lemma yields
`p + 1` unrestricted `p^(2k)`-equiangular lines in `ℚ_[p]^3` — proving
`n_max(ℚ_[p]^3, γ > 1) = p + 1` for every odd prime `p`. -/
theorem regime3_dim3_sharp_all_odd_primes (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ τ : Fin (p + 1) → Fin 3 → ℚ_[p],
      IsUnrestrictedEquiangular ((p : ℝ) ^ (2 * k)) τ := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨a0, b0, hab0⟩ := exists_sq_add_sq_eq_neg_one_zmod p hp2
  let a : ℤ_[p] := (a0.val : ℤ_[p])
  let b : ℤ_[p] := (b0.val : ℤ_[p])
  have ha_mod : PadicInt.toZMod a = a0 := by simp [a]
  have hb_mod : PadicInt.toZMod b = b0 := by simp [b]
  -- Parametrize P^1(F_p) by (u_i, w_i) for i ∈ Fin (p + 1): (1, i) for i < p, (0, 1) for i = p.
  let u : Fin (p + 1) → ℤ_[p] := fun i => if i.val < p then 1 else 0
  let w : Fin (p + 1) → ℤ_[p] := fun i => if i.val < p then (i.val : ℤ_[p]) else 1
  let vx : Fin (p + 1) → ℤ_[p] := fun i => (w i ^ 2 - u i ^ 2) * a - 2 * u i * w i * b
  let vy : Fin (p + 1) → ℤ_[p] := fun i => (u i ^ 2 - w i ^ 2) * b - 2 * u i * w i * a
  let vz : Fin (p + 1) → ℤ_[p] := fun i => u i ^ 2 + w i ^ 2
  have hdet_ne : ∀ i j : Fin (p + 1), i ≠ j →
      PadicInt.toZMod (u i * w j - u j * w i) ≠ 0 := by
    intro i j hij
    dsimp only [u, w]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p
    · simp only [hi, hj, ↓reduceIte, one_mul, map_sub, map_natCast]
      intro h0
      have heq : (j.val : ZMod p) = (i.val : ZMod p) := sub_eq_zero.mp h0
      have hval : j.val = i.val := by
        have hmod : j.val % p = i.val % p := by
          have := congrArg ZMod.val heq
          simpa [ZMod.val_natCast] using this
        rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hmod
        exact hmod
      exact hij (Fin.ext hval.symm)
    · simp [hi, hj]
    · simp [hi, hj]
    · exfalso; exact hij (Fin.ext (by omega))
  have hdot_mod : ∀ i j : Fin (p + 1),
      PadicInt.toZMod (vx i * vx j + vy i * vy j + vz i * vz j) =
        2 * (PadicInt.toZMod (u i * w j - u j * w i)) ^ 2 := by
    intro i j
    simp only [vx, vy, vz, map_add, map_sub, map_mul, map_pow, ha_mod, hb_mod, map_ofNat]
    linear_combination
      ((PadicInt.toZMod (w i) ^ 2 - PadicInt.toZMod (u i) ^ 2) *
        (PadicInt.toZMod (w j) ^ 2 - PadicInt.toZMod (u j) ^ 2) +
       4 * PadicInt.toZMod (u i) * PadicInt.toZMod (w i) *
        PadicInt.toZMod (u j) * PadicInt.toZMod (w j)) * hab0
  have h2neZ : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have := Nat.le_of_dvd (by decide) hd; have := hp_prime.two_le; omega
  have hlift : ∀ i : Fin (p + 1),
      ∃ x' y' z' : ℤ_[p],
        PadicInt.toZMod x' = PadicInt.toZMod (vx i) ∧
        PadicInt.toZMod y' = PadicInt.toZMod (vy i) ∧
        PadicInt.toZMod z' = PadicInt.toZMod (vz i) ∧
        x' ^ 2 + y' ^ 2 + z' ^ 2 = (p : ℤ_[p]) ^ (2 * k) := by
    intro i
    have hiso : PadicInt.toZMod (vx i ^ 2 + vy i ^ 2 + vz i ^ 2) = 0 := by
      have h := hdot_mod i i
      simp only [sq]
      rw [h, sub_self, map_zero, zero_pow two_ne_zero, mul_zero]
    have hne : PadicInt.toZMod (vx i) ≠ 0 ∨ PadicInt.toZMod (vy i) ≠ 0 ∨ PadicInt.toZMod (vz i) ≠ 0 := by
      by_contra hall
      push Not at hall
      let j : Fin (p + 1) := if i.val = 0 then ⟨1, by have := hp_prime.two_le; omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        dsimp only [j]; split_ifs with hi0
        · intro heq; have hval : i.val = 1 := congrArg Fin.val heq; omega
        · intro heq; have hval : i.val = 0 := congrArg Fin.val heq; omega
      have h0 : PadicInt.toZMod (vx i * vx j + vy i * vy j + vz i * vz j) = 0 := by
        simp only [map_add, map_mul, hall.1, hall.2.1, hall.2.2, zero_mul, add_zero]
      rw [hdot_mod i j] at h0
      exact hdet_ne i j hij (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left h2neZ))
    exact hensel_lift_conic_point hp2 hk (vx i) (vy i) (vz i) hiso hne
  choose lx ly lz hlx hly hlz hleq using hlift
  let invPk : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹
  let τ : Fin (p + 1) → Fin 3 → ℚ_[p] := fun i =>
    vec3 (invPk * (lx i : ℚ_[p])) (invPk * (ly i : ℚ_[p])) (invPk * (lz i : ℚ_[p]))
  have hpk_ne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp_prime.ne_zero)
  refine ⟨τ, ?_, ?_⟩
  · intro i
    dsimp only [τ]
    rw [padicDot_vec3]
    have hsq : (lx i : ℚ_[p]) ^ 2 + (ly i : ℚ_[p]) ^ 2 + (lz i : ℚ_[p]) ^ 2 = (p : ℚ_[p]) ^ (2 * k) := by
      have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hleq i)
      simpa using h
    have hfac : invPk * (lx i : ℚ_[p]) * (invPk * (lx i : ℚ_[p])) +
        invPk * (ly i : ℚ_[p]) * (invPk * (ly i : ℚ_[p])) +
        invPk * (lz i : ℚ_[p]) * (invPk * (lz i : ℚ_[p])) =
        invPk ^ 2 * ((lx i : ℚ_[p]) ^ 2 + (ly i : ℚ_[p]) ^ 2 + (lz i : ℚ_[p]) ^ 2) := by ring
    rw [hfac, hsq]
    dsimp only [invPk]
    have h2k : (p : ℚ_[p]) ^ (2 * k) = ((p : ℚ_[p]) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2k]
    field_simp [hpk_ne]
  · intro i j hij
    dsimp only [τ]
    rw [padicDot_vec3]
    let dotZ : ℤ_[p] := lx i * lx j + ly i * ly j + lz i * lz j
    have hdot_ne0 : PadicInt.toZMod dotZ ≠ 0 := by
      dsimp only [dotZ]
      simp only [map_add, map_mul, hlx, hly, hlz]
      have h1 : PadicInt.toZMod (vx i) * PadicInt.toZMod (vx j) +
          PadicInt.toZMod (vy i) * PadicInt.toZMod (vy j) +
          PadicInt.toZMod (vz i) * PadicInt.toZMod (vz j) =
          PadicInt.toZMod (vx i * vx j + vy i * vy j + vz i * vz j) := by simp
      rw [h1, hdot_mod i j]
      exact mul_ne_zero h2neZ (pow_ne_zero 2 (hdet_ne i j hij))
    have hdot_norm : ‖(dotZ : ℚ_[p])‖ = 1 := by
      have hnot : ¬ ‖dotZ‖ < 1 := by
        intro hlt
        have hdvd := (PadicInt.norm_lt_one_iff_dvd dotZ).mp hlt
        have hmem : dotZ ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
          rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hdvd
        rw [← PadicInt.ker_toZMod] at hmem
        exact hdot_ne0 hmem
      exact le_antisymm dotZ.2 (not_lt.mp hnot)
    have hfac : invPk * (lx i : ℚ_[p]) * (invPk * (lx j : ℚ_[p])) +
        invPk * (ly i : ℚ_[p]) * (invPk * (ly j : ℚ_[p])) +
        invPk * (lz i : ℚ_[p]) * (invPk * (lz j : ℚ_[p])) =
        invPk ^ 2 * (dotZ : ℚ_[p]) := by
      simp only [dotZ, PadicInt.coe_add, PadicInt.coe_mul]; ring
    rw [hfac, norm_mul, hdot_norm, mul_one]
    dsimp only [invPk]
    rw [norm_pow, norm_inv, norm_pow, Padic.norm_p]
    simp [inv_pow, ← pow_mul, mul_comm]

/-! ### Explicit Hensel Witnesses Beating `n ≤ d` and Bypassing Krishna Thm. 2.12 -/

section ExplicitWitnesses

/-- **Witness Theorem 1 (`n = 4` in `ℚ_[3]^3`, `γ = 9`, beating `n ≤ d = 3` and bypassing Krishna Thm. 2.12).** -/
theorem regime3_witness_q3_d3_n4 :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ τ : Fin 4 → Fin 3 → ℚ_[3],
      IsUnrestrictedEquiangular ((3 : ℝ) ^ 2) τ ∧
      (padicDot (τ 0) (τ 1)) ^ 2 ≠ (padicDot (τ 0) (τ 2)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F : Polynomial ℤ_[3] := Polynomial.X ^ 2 - Polynomial.C (7 : ℤ_[3])
  have hcond : ‖Polynomial.aeval (1 : ℤ_[3]) F‖ < ‖Polynomial.aeval (1 : ℤ_[3]) F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (1 : ℤ_[3]) F = (-6 : ℤ_[3]) := by simp [F]; norm_num
    have hFda : Polynomial.aeval (1 : ℤ_[3]) F.derivative = (2 : ℤ_[3]) := by
      have hd : F.derivative = 2 * Polynomial.X := by simp [F]; ring
      simp [hd]
    rw [hFa, hFda]
    have h2 : ‖(2 : ℤ_[3])‖ = 1 := by
      simpa using padicInt_norm_int_eq_one_of_not_dvd (p := 3) 2 (by decide)
    have h6 : ‖(-6 : ℤ_[3])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      exact ⟨-2, by norm_num⟩
    rw [h2, one_pow]
    exact h6
  obtain ⟨a, ha_root, -, -, -⟩ := hensels_lemma hcond
  have ha2 : (a : ℚ_[3]) ^ 2 = 7 := by
    have h0 : a ^ 2 - (7 : ℤ_[3]) = 0 := by simpa [F] using ha_root
    have h1 : ((a ^ 2 : ℤ_[3]) : ℚ_[3]) = ((7 : ℤ_[3]) : ℚ_[3]) :=
      congrArg (fun z : ℤ_[3] => (z : ℚ_[3])) (sub_eq_zero.mp h0)
    have h7 : ((7 : ℤ_[3]) : ℚ_[3]) = 7 := by norm_cast
    rw [PadicInt.coe_pow, h7] at h1
    exact h1
  let s : ℚ_[3] := (a : ℚ_[3])
  let inv3 : ℚ_[3] := (3 : ℚ_[3])⁻¹
  let τ : Fin 4 → Fin 3 → ℚ_[3] := fun i =>
    match i.val with
    | 0 => vec3 inv3 inv3 (inv3 * s)
    | 1 => vec3 inv3 inv3 (-(inv3 * s))
    | 2 => vec3 inv3 (-inv3) (inv3 * s)
    | _ => vec3 inv3 (-inv3) (-(inv3 * s))
  have hnorm_inv3sq : ‖inv3 ^ 2‖ = (3 : ℝ) ^ 2 := by
    dsimp only [inv3]
    rw [norm_pow, norm_inv, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_cast, Padic.norm_p, inv_inv]
    norm_cast
  have hnorm_mul : ∀ z : ℤ, ¬ ((3 : ℤ) ∣ z) → ‖(z : ℚ_[3]) * inv3 ^ 2‖ = (3 : ℝ) ^ 2 := by
    intro z hz
    rw [norm_mul, padic_norm_int_eq_one_of_not_dvd (p := 3) z hz, one_mul, hnorm_inv3sq]
  have h9 : (9 : ℚ_[3]) * inv3 ^ 2 = 1 := by dsimp only [inv3]; norm_num
  have hs2 : s ^ 2 = 7 := ha2
  have hτ_cases : ∀ i : Fin 4,
      (i = 0 ∧ τ i = vec3 inv3 inv3 (inv3 * s)) ∨
      (i = 1 ∧ τ i = vec3 inv3 inv3 (-(inv3 * s))) ∨
      (i = 2 ∧ τ i = vec3 inv3 (-inv3) (inv3 * s)) ∨
      (i = 3 ∧ τ i = vec3 inv3 (-inv3) (-(inv3 * s))) := by
    intro i; fin_cases i
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; exact ⟨rfl, rfl⟩
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases hτ_cases i with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;>
    · rw [hi, padicDot_vec3]
      have heq : (∀ x : ℚ_[3], x = 9 * inv3 ^ 2 → x = 1) := fun _ h => h.trans h9
      refine heq _ ?_
      linear_combination inv3 ^ 2 * hs2
  · intro i j hij
    have hval_cases : ∀ x : ℚ_[3],
        (x = ((-5 : ℤ) : ℚ_[3]) * inv3 ^ 2 ∨
         x = ((7 : ℤ) : ℚ_[3]) * inv3 ^ 2 ∨
         x = ((-7 : ℤ) : ℚ_[3]) * inv3 ^ 2) → ‖x‖ = (3 : ℝ) ^ 2 := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hnorm_mul (-5) (by decide)
      · exact hnorm_mul 7 (by decide)
      · exact hnorm_mul (-7) (by decide)
    rcases hτ_cases i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
    rcases hτ_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    · first
      | exact absurd rfl hij
      | (apply hval_cases
         rw [hi, hj, padicDot_vec3]
         first
         | (left; push_cast; linear_combination -inv3 ^ 2 * hs2)
         | (right; left; push_cast; linear_combination inv3 ^ 2 * hs2)
         | (right; right; push_cast; linear_combination -inv3 ^ 2 * hs2))
  · have h01 : padicDot (τ 0) (τ 1) = -5 * inv3 ^ 2 := by
      change padicDot (vec3 inv3 inv3 (inv3 * s)) (vec3 inv3 inv3 (-(inv3 * s))) = -5 * inv3 ^ 2
      rw [padicDot_vec3]
      linear_combination -inv3 ^ 2 * hs2
    have h02 : padicDot (τ 0) (τ 2) = 7 * inv3 ^ 2 := by
      change padicDot (vec3 inv3 inv3 (inv3 * s)) (vec3 inv3 (-inv3) (inv3 * s)) = 7 * inv3 ^ 2
      rw [padicDot_vec3]
      linear_combination inv3 ^ 2 * hs2
    rw [h01, h02]
    intro heq
    have hinv_ne : inv3 ^ 4 ≠ 0 := by dsimp only [inv3]; norm_num
    have h24 : (24 : ℚ_[3]) * inv3 ^ 4 = 0 := by linear_combination -heq
    have : (24 : ℚ_[3]) = 0 := (mul_eq_zero.mp h24).resolve_right hinv_ne
    norm_num at this

/-- **Witness Theorem 2 (`n = 6` in `ℚ_[5]^3`, `γ = 25`, beating `n ≤ d = 3` by `2×` and bypassing Krishna Thm. 2.12).** -/
theorem regime3_witness_q5_d3_n6 :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ τ : Fin 6 → Fin 3 → ℚ_[5],
      IsUnrestrictedEquiangular ((5 : ℝ) ^ 2) τ ∧
      (padicDot (τ 0) (τ 1)) ^ 2 ≠ (padicDot (τ 0) (τ 2)) ^ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 - Polynomial.C (24 : ℤ_[5])
  have hcond : ‖Polynomial.aeval (2 : ℤ_[5]) F‖ < ‖Polynomial.aeval (2 : ℤ_[5]) F.derivative‖ ^ 2 := by
    have hFa : Polynomial.aeval (2 : ℤ_[5]) F = (-20 : ℤ_[5]) := by simp [F]; norm_num
    have hFda : Polynomial.aeval (2 : ℤ_[5]) F.derivative = (4 : ℤ_[5]) := by
      have hd : F.derivative = 2 * Polynomial.X := by simp [F]; ring
      simp [hd]; norm_num
    rw [hFa, hFda]
    have h4 : ‖(4 : ℤ_[5])‖ = 1 := by
      simpa using padicInt_norm_int_eq_one_of_not_dvd (p := 5) 4 (by decide)
    have h20 : ‖(-20 : ℤ_[5])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      exact ⟨-4, by norm_num⟩
    rw [h4, one_pow]
    exact h20
  obtain ⟨a, ha_root, -, -, -⟩ := hensels_lemma hcond
  have ha2 : (a : ℚ_[5]) ^ 2 = 24 := by
    have h0 : a ^ 2 - (24 : ℤ_[5]) = 0 := by simpa [F] using ha_root
    have h1 : ((a ^ 2 : ℤ_[5]) : ℚ_[5]) = ((24 : ℤ_[5]) : ℚ_[5]) :=
      congrArg (fun z : ℤ_[5] => (z : ℚ_[5])) (sub_eq_zero.mp h0)
    have h24c : ((24 : ℤ_[5]) : ℚ_[5]) = 24 := by norm_cast
    rw [PadicInt.coe_pow, h24c] at h1
    exact h1
  let s : ℚ_[5] := (a : ℚ_[5])
  let inv5 : ℚ_[5] := (5 : ℚ_[5])⁻¹
  let τ : Fin 6 → Fin 3 → ℚ_[5] := fun i =>
    match i.val with
    | 0 => vec3 0 inv5 (inv5 * s)
    | 1 => vec3 0 inv5 (-(inv5 * s))
    | 2 => vec3 inv5 0 (inv5 * s)
    | 3 => vec3 inv5 0 (-(inv5 * s))
    | 4 => vec3 inv5 (inv5 * s) 0
    | _ => vec3 inv5 (-(inv5 * s)) 0
  have hs_norm : ‖s‖ = 1 := by
    have h24 : ‖s ^ 2‖ = 1 := by
      rw [ha2, show (24 : ℚ_[5]) = ((24 : ℤ) : ℚ_[5]) by norm_cast]
      exact padic_norm_int_eq_one_of_not_dvd (p := 5) 24 (by decide)
    rw [norm_pow] at h24
    have hnn := norm_nonneg s
    nlinarith
  have hnorm_inv5sq : ‖inv5 ^ 2‖ = (5 : ℝ) ^ 2 := by
    dsimp only [inv5]
    rw [norm_pow, norm_inv, show (5 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by norm_cast, Padic.norm_p, inv_inv]
    norm_cast
  have h25 : (25 : ℚ_[5]) * inv5 ^ 2 = 1 := by dsimp only [inv5]; norm_num
  have hnorm_val : ∀ x : ℚ_[5],
      (x = inv5 ^ 2 ∨ x = -23 * inv5 ^ 2 ∨ x = 24 * inv5 ^ 2 ∨ x = -24 * inv5 ^ 2 ∨
       x = s * inv5 ^ 2 ∨ x = -s * inv5 ^ 2) → ‖x‖ = (5 : ℝ) ^ 2 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnorm_inv5sq
    · rw [norm_mul, show (-23 : ℚ_[5]) = ((-23 : ℤ) : ℚ_[5]) by norm_cast,
          padic_norm_int_eq_one_of_not_dvd (p := 5) (-23) (by decide), one_mul, hnorm_inv5sq]
    · rw [norm_mul, show (24 : ℚ_[5]) = ((24 : ℤ) : ℚ_[5]) by norm_cast,
          padic_norm_int_eq_one_of_not_dvd (p := 5) 24 (by decide), one_mul, hnorm_inv5sq]
    · rw [norm_mul, show (-24 : ℚ_[5]) = ((-24 : ℤ) : ℚ_[5]) by norm_cast,
          padic_norm_int_eq_one_of_not_dvd (p := 5) (-24) (by decide), one_mul, hnorm_inv5sq]
    · rw [norm_mul, hs_norm, one_mul, hnorm_inv5sq]
    · rw [norm_mul, norm_neg, hs_norm, one_mul, hnorm_inv5sq]
  have hs2 : s ^ 2 = 24 := ha2
  have hτ_cases : ∀ i : Fin 6,
      (i = 0 ∧ τ i = vec3 0 inv5 (inv5 * s)) ∨
      (i = 1 ∧ τ i = vec3 0 inv5 (-(inv5 * s))) ∨
      (i = 2 ∧ τ i = vec3 inv5 0 (inv5 * s)) ∨
      (i = 3 ∧ τ i = vec3 inv5 0 (-(inv5 * s))) ∨
      (i = 4 ∧ τ i = vec3 inv5 (inv5 * s) 0) ∨
      (i = 5 ∧ τ i = vec3 inv5 (-(inv5 * s)) 0) := by
    intro i; fin_cases i
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; right; right; exact ⟨rfl, rfl⟩
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases hτ_cases i with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;>
    · rw [hi, padicDot_vec3]
      have heq : (∀ x : ℚ_[5], x = 25 * inv5 ^ 2 → x = 1) := fun _ h => h.trans h25
      refine heq _ ?_
      linear_combination inv5 ^ 2 * hs2
  · intro i j hij
    rcases hτ_cases i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
    rcases hτ_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
    · first
      | exact absurd rfl hij
      | (apply hnorm_val
         rw [hi, hj, padicDot_vec3]
         first
         | (left; ring1)
         | (right; left; linear_combination -inv5 ^ 2 * hs2)
         | (right; right; left; linear_combination inv5 ^ 2 * hs2)
         | (right; right; right; left; linear_combination -inv5 ^ 2 * hs2)
         | (right; right; right; right; left; ring1)
         | (right; right; right; right; right; ring1))
  · have h01 : padicDot (τ 0) (τ 1) = -23 * inv5 ^ 2 := by
      change padicDot (vec3 0 inv5 (inv5 * s)) (vec3 0 inv5 (-(inv5 * s))) = -23 * inv5 ^ 2
      rw [padicDot_vec3]; linear_combination -inv5 ^ 2 * hs2
    have h02 : padicDot (τ 0) (τ 2) = 24 * inv5 ^ 2 := by
      change padicDot (vec3 0 inv5 (inv5 * s)) (vec3 inv5 0 (inv5 * s)) = 24 * inv5 ^ 2
      rw [padicDot_vec3]; linear_combination inv5 ^ 2 * hs2
    rw [h01, h02]
    intro heq
    have hinv_ne : inv5 ^ 4 ≠ 0 := by dsimp only [inv5]; norm_num
    have h47 : (47 : ℚ_[5]) * inv5 ^ 4 = 0 := by linear_combination -heq
    have : (47 : ℚ_[5]) = 0 := (mul_eq_zero.mp h47).resolve_right hinv_ne
    norm_num at this

end ExplicitWitnesses

end PadicEquiangular
