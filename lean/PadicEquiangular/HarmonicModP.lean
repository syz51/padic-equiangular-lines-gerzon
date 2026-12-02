import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import PadicEquiangular.Defs

/-!
# Mod-$p$ Algebraic & Polynomial Core for Regime III

Proves:
- `rank_J_sub_I_zmod`: exact `ZMod p`-rank of `J_n - I_n`.
- `mvPolynomial_homogeneous_finrank`: exact dimension `C(r + k - 1, k)` of homogeneous
  degree-`k` polynomials over a field `K`.
- `harmonic_quotient_bound_zmod` & `harmonic_quotient_sharp_bound_zmod`: universal and
  sharp mod-`p` isotropic harmonic polynomial quotient bounds.
- `conic_bound_dim3_zmod`: exact `n ≤ p + 1` bound for isotropic pairwise non-orthogonal
  vectors in `F_p^r` (`r ≤ 3`) for every odd prime `p`.
-/

namespace PadicEquiangular

open scoped BigOperators

/-- **Lemma (Exact Mod-$p$ Rank of `J_n - I_n`).** -/
theorem rank_J_sub_I_zmod (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (matJSubI p n).rank = if p ∣ (n - 1) then n - 1 else n := by
  let L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) := Matrix.toLin' (matJSubI p n)
  have hker_eq : ∀ v : Fin n → ZMod p,
      v ∈ LinearMap.ker L ↔ (∀ i, v i = ∑ j : Fin n, v j) ∧ ((n - 1 : ℕ) : ZMod p) * (∑ j : Fin n, v j) = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have hcoord : ∀ i : Fin n, v i = ∑ j : Fin n, v j := by
        intro i
        have hi := congrFun hv i
        simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matJSubI, Pi.zero_apply] at hi
        have hsum : (∑ j : Fin n, (if i = j then (0 : ZMod p) else 1) * v j) = (∑ j : Fin n, v j) - v i := by
          have h1 : ∑ j : Fin n, (if i = j then (0 : ZMod p) else 1) * v j =
              ∑ j ∈ Finset.univ.erase i, v j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte, zero_mul, zero_add]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hne]
          rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        rw [hsum] at hi
        exact (sub_eq_zero.mp hi).symm
      refine ⟨hcoord, ?_⟩
      have htot : ∑ i : Fin n, v i = (n : ZMod p) * (∑ j : Fin n, v j) := by
        calc ∑ i : Fin n, v i = ∑ _i : Fin n, (∑ j : Fin n, v j) :=
              Finset.sum_congr rfl (fun i _ => hcoord i)
          _ = (n : ZMod p) * (∑ j : Fin n, v j) := by simp
      have hsub : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hsub]
      linear_combination -htot
    · rintro ⟨hcoord, _⟩
      ext i
      simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matJSubI, Pi.zero_apply]
      have hsum : (∑ j : Fin n, (if i = j then (0 : ZMod p) else 1) * v j) = (∑ j : Fin n, v j) - v i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_add]
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [hsum, hcoord i, sub_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank (ZMod p) (Fin n → ZMod p) = n := by simp
  have hrk : (matJSubI p n).rank = Module.finrank (ZMod p) (LinearMap.range L) := rfl
  rw [hdom, ← hrk] at hrn
  split_ifs with hdvd
  · have hker_span : LinearMap.ker L = Submodule.span (ZMod p) {fun _ : Fin n => (1 : ZMod p)} := by
      ext v
      rw [hker_eq, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨hcoord, _⟩
        refine ⟨∑ j : Fin n, v j, ?_⟩
        ext i
        simp [hcoord i]
      · rintro ⟨c, rfl⟩
        have hzero : ((n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n - 1) p).mpr hdvd
        have hsum : ∑ _j : Fin n, c = (n : ZMod p) * c := by simp
        have hnc : (n : ZMod p) * c = c := by
          have hn1 : (n : ZMod p) = ((n - 1 : ℕ) : ZMod p) + 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]; ring
          rw [hn1, hzero, zero_add, one_mul]
        refine ⟨fun i => by simp [hsum, hnc], by simp [hzero]⟩
    have hone_ne : (fun _ : Fin n => (1 : ZMod p)) ≠ 0 := by
      intro h0
      have hi0 : (1 : ZMod p) = 0 := congrFun h0 ⟨0, hn⟩
      exact one_ne_zero hi0
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L) = 1 := by
      rw [hker_span, finrank_span_singleton hone_ne]
    omega
  · have hker_bot : LinearMap.ker L = ⊥ := by
      ext v
      rw [hker_eq, Submodule.mem_bot]
      constructor
      · rintro ⟨hcoord, hmul⟩
        have hne : ((n - 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          exact hdvd ((ZMod.natCast_eq_zero_iff (n - 1) p).mp h0)
        have hs0 : ∑ j : Fin n, v j = 0 := (mul_eq_zero.mp hmul).resolve_left hne
        ext i
        rw [hcoord i, hs0]; rfl
      · rintro rfl
        simp
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L) = 0 := by
      rw [hker_bot, finrank_bot]
    omega

lemma rank_J_sub_I_zmod_ge (p n : ℕ) [Fact p.Prime] :
    n - 1 ≤ (matJSubI p n).rank := by
  by_cases hn : 1 ≤ n
  · rw [rank_J_sub_I_zmod p n hn]
    split_ifs <;> omega
  · have hn0 : n = 0 := by omega
    subst hn0; simp

/-- Dimension of the space of homogeneous degree-`k` polynomials in `r` variables over a field `K`. -/
theorem mvPolynomial_homogeneous_finrank (K : Type*) [Field K] {r : ℕ} (_hr : 1 ≤ r) (k : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin r) K k) = (r + k - 1).choose k := by
  let S : Set (Fin r →₀ ℕ) := {d | d.degree = k}
  have hsub : MvPolynomial.homogeneousSubmodule (Fin r) K k =
      AddMonoidAlgebra.supported K K S :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin r) K k
  let toSym : S → Sym (Fin r) k := fun ⟨d, hd⟩ =>
    ⟨Finsupp.toMultiset d, by
      rw [Finsupp.card_toMultiset]
      exact hd⟩
  let ofSym : Sym (Fin r) k → S := fun s =>
    ⟨Multiset.toFinsupp s.1, by
      change (Multiset.toFinsupp s.1).degree = k
      have hcard : (Finsupp.toMultiset (Multiset.toFinsupp s.1)).card = (Multiset.toFinsupp s.1).degree :=
        Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
      rw [← hcard, Multiset.toFinsupp_toMultiset]
      exact s.2⟩
  let e : S ≃ Sym (Fin r) k :=
    { toFun := toSym
      invFun := ofSym
      left_inv := fun ⟨d, _⟩ => by ext; simp [toSym, ofSym]
      right_inv := fun s => by ext; simp [toSym, ofSym] }
  let _instFinS : Fintype S := Fintype.ofEquiv (Sym (Fin r) k) e.symm
  let equivFinsupp : MvPolynomial (Fin r) K ≃ₗ[K] ((Fin r →₀ ℕ) →₀ K) :=
    { toFun := AddMonoidAlgebra.coeff
      invFun := AddMonoidAlgebra.ofCoeff
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap_sub : Submodule.map (equivFinsupp : MvPolynomial (Fin r) K →ₗ[K] ((Fin r →₀ ℕ) →₀ K))
      (MvPolynomial.homogeneousSubmodule (Fin r) K k) = Finsupp.supported K K S := by
    rw [hsub]
    ext f
    simp only [Submodule.mem_map, AddMonoidAlgebra.mem_supported, Finsupp.mem_supported]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hf
      exact ⟨equivFinsupp.symm f, hf, rfl⟩
  let e1 : MvPolynomial.homogeneousSubmodule (Fin r) K k ≃ₗ[K] Finsupp.supported K K S :=
    (equivFinsupp.submoduleMap (MvPolynomial.homogeneousSubmodule (Fin r) K k)).trans
      (LinearEquiv.ofEq _ _ hmap_sub)
  let hequiv : MvPolynomial.homogeneousSubmodule (Fin r) K k ≃ₗ[K] (S →₀ K) :=
    e1.trans (Finsupp.supportedEquivFinsupp S)
  rw [LinearEquiv.finrank_eq hequiv, Module.finrank_finsupp_self, Fintype.card_congr e,
      Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Strict monotonicity of `harmonicDim s p` in `s ≥ 1` for every prime `p`. -/
lemma harmonicDim_strictMono {p : ℕ} [Fact p.Prime] {s d : ℕ} (hs : 1 ≤ s) (hsd : s < d) :
    harmonicDim s p < harmonicDim d p := by
  have hp_prime : p.Prime := Fact.out
  have hstep : ∀ t : ℕ, 1 ≤ t → harmonicDim t p < harmonicDim (t + 1) p := by
    intro t ht
    unfold harmonicDim
    split_ifs with hp2
    · omega
    · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      have hp1 : t + 1 + p - 2 = (t + p - 2) + 1 := by omega
      have hp3' : t + 1 + p - 4 = (t + p - 4) + 1 := by omega
      have hpas1 : (t + 1 + p - 2).choose (p - 1) =
          (t + p - 2).choose (p - 2) + (t + p - 2).choose (p - 1) := by
        rw [hp1, show p - 1 = (p - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have hchoose_le : ∀ a b : ℕ, a.choose b ≤ (a + 2).choose (b + 2) := by
        intro a b
        have h1 : a.choose b ≤ (a + 1).choose (b + 1) := by
          rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
        have h2 : (a + 1).choose (b + 1) ≤ (a + 2).choose (b + 2) := by
          rw [Nat.choose_succ_succ (a + 1) (b + 1)]; exact Nat.le_add_right _ _
        exact h1.trans h2
      by_cases hp3eq : p = 3
      · subst hp3eq
        have h0 : (t + 1 + 3 - 4).choose (3 - 3) = 1 := by simp
        have h1 : (t + 3 - 4).choose (3 - 3) = 1 := by simp
        have hpos : 1 ≤ (t + 3 - 2).choose (3 - 2) := by
          rw [show t + 3 - 2 = t + 1 by omega, show 3 - 2 = 1 by decide, Nat.choose_one_right]
          omega
        have hge : 1 ≤ (t + 3 - 2).choose (3 - 1) := by
          rw [show t + 3 - 2 = t + 1 by omega, show 3 - 1 = 2 by decide]
          exact Nat.choose_pos (by omega)
        rw [hpas1, h0, h1]
        omega
      · have hpas3 : (t + 1 + p - 4).choose (p - 3) =
            (t + p - 4).choose (p - 4) + (t + p - 4).choose (p - 3) := by
          rw [hp3', show p - 3 = (p - 4) + 1 by omega, Nat.choose_succ_succ, add_comm]
        have hge1 : (t + p - 4).choose (p - 3) ≤ (t + p - 2).choose (p - 1) := by
          simpa [show t + p - 4 + 2 = t + p - 2 by omega, show p - 3 + 2 = p - 1 by omega] using
            hchoose_le (t + p - 4) (p - 3)
        have hlt2 : (t + p - 4).choose (p - 4) < (t + p - 2).choose (p - 2) := by
          have h1 : (t + p - 4).choose (p - 4) < (t + p - 3).choose (p - 3) := by
            have hss : (t + p - 3).choose (p - 3) =
                (t + p - 4).choose (p - 4) + (t + p - 4).choose (p - 3) := by
              rw [show t + p - 3 = (t + p - 4) + 1 by omega, show p - 3 = (p - 4) + 1 by omega,
                Nat.choose_succ_succ]
            have hpos : 0 < (t + p - 4).choose (p - 3) := Nat.choose_pos (by omega)
            omega
          have h2 : (t + p - 3).choose (p - 3) ≤ (t + p - 2).choose (p - 2) := by
            rw [show t + p - 2 = (t + p - 3) + 1 by omega, show p - 2 = (p - 3) + 1 by omega,
              Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
          exact lt_of_lt_of_le h1 h2
        rw [hpas1, hpas3]
        omega
  have hrec : ∀ k : ℕ, harmonicDim s p < harmonicDim (s + k + 1) p := by
    intro k
    induction k with
    | zero => exact hstep s hs
    | succ k ih =>
      exact lt_trans ih (hstep (s + k + 1) (by omega))
  have hd_eq : d = s + (d - s - 1) + 1 := by omega
  rw [hd_eq]
  exact hrec (d - s - 1)

lemma harmonicDim_mono {p : ℕ} [Fact p.Prime] {s d : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    harmonicDim s p ≤ harmonicDim d p := by
  rcases eq_or_lt_of_le hsd with rfl | hlt
  · exact le_refl _
  · exact (harmonicDim_strictMono hs hlt).le

lemma sharpModPBound_mono {p : ℕ} [Fact p.Prime] {s d : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    sharpModPBound s p ≤ sharpModPBound d p := by
  rcases eq_or_lt_of_le hsd with rfl | hlt
  · exact le_refl _
  · have hlt_dim : harmonicDim s p < harmonicDim d p := harmonicDim_strictMono hs hlt
    unfold sharpModPBound
    split_ifs <;> omega

/-- Core rank bound: the `ZMod p`-rank of `J_n - I_n` is bounded by `harmonicDim r p`
whenever `B` is symmetric on `F_p^r` with isotropic pairwise non-orthogonal vectors `v_1, ..., v_n`. -/
theorem harmonic_quotient_rank_le_zmod
    {p r n : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hn : 2 ≤ n)
    (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hB_symm : ∀ x y, B x y = B y x)
    (v : Fin n → Fin r → ZMod p)
    (hiso : ∀ i, B (v i) (v i) = 0)
    (hoff : ∀ i j, i ≠ j → B (v i) (v j) ≠ 0) :
    (matJSubI p n).rank ≤ harmonicDim r p := by
  have hp_prime : p.Prime := Fact.out
  let linPoly : Fin n → MvPolynomial (Fin r) (ZMod p) := fun k =>
    ∑ a : Fin r, MvPolynomial.C (B (Pi.single a 1) (v k)) * MvPolynomial.X a
  have hlin_eval : ∀ k (x : Fin r → ZMod p), MvPolynomial.eval x (linPoly k) = B x (v k) := by
    intro k x
    dsimp only [linPoly]
    rw [map_sum]
    have hx : x = ∑ a : Fin r, x a • Pi.single a (1 : ZMod p) := by
      ext b; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
  have hlin_hom : ∀ k, linPoly k ∈ MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) 1 := by
    intro k
    refine Submodule.sum_mem _ (fun a _ => ?_)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin r) (B (Pi.single a 1) (v k))).mul
      (MvPolynomial.isHomogeneous_X (ZMod p) a)
  let ev : MvPolynomial (Fin r) (ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun f i => MvPolynomial.eval (v i) f
      map_add' := fun f g => by ext i; simp
      map_smul' := fun c f => by ext i; simp }
  let fk : Fin n → MvPolynomial (Fin r) (ZMod p) := fun k => (linPoly k) ^ (p - 1)
  have hfk_hom : ∀ k, fk k ∈ MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) (p - 1) := by
    intro k
    dsimp only [fk]
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have h1 : (linPoly k).IsHomogeneous 1 := hlin_hom k
    simpa using h1.pow (p - 1)
  have hfk_eval : ∀ i k, ev (fk k) i = matJSubI p n i k := by
    intro i k
    dsimp only [ev, fk, matJSubI]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_pow, hlin_eval]
    by_cases hik : i = k
    · subst hik
      rw [hiso i, zero_pow (by have := hp_prime.two_le; omega)]
      simp
    · simp only [hik, ↓reduceIte]
      exact ZMod.pow_card_sub_one_eq_one (hoff i k hik)
  unfold harmonicDim
  split_ifs with hp2
  · let V1 := MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) 1
    have : Module.Finite (ZMod p) V1 :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin r) (ZMod p) 1)
    let ev1 : V1 →ₗ[ZMod p] (Fin n → ZMod p) := ev.comp V1.subtype
    have hrange_le : LinearMap.range (Matrix.toLin' (matJSubI p n)) ≤ LinearMap.range ev1 := by
      rintro y ⟨c, rfl⟩
      have hmem : ∑ k : Fin n, c k • fk k ∈ V1 := by
        refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ?_)
        have hk := hfk_hom k
        rw [show p - 1 = 1 by omega] at hk
        exact hk
      refine ⟨⟨∑ k : Fin n, c k • fk k, hmem⟩, ?_⟩
      ext i
      simp only [ev1, LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hfk_eval i k, mul_comm]
    have hdim1 : Module.finrank (ZMod p) V1 = r := by
      dsimp only [V1]
      rw [mvPolynomial_homogeneous_finrank (ZMod p) hr 1]
      simp [show r + 1 - 1 = r by omega]
    calc (matJSubI p n).rank
        = Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (matJSubI p n))) := rfl
      _ ≤ Module.finrank (ZMod p) (LinearMap.range ev1) := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank (ZMod p) V1 := LinearMap.finrank_range_le ev1
      _ = r := hdim1
  · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    let qB : MvPolynomial (Fin r) (ZMod p) :=
      ∑ a : Fin r, ∑ b : Fin r, MvPolynomial.C (B (Pi.single a 1) (Pi.single b 1)) *
        (MvPolynomial.X a * MvPolynomial.X b)
    have hqB_eval : ∀ x : Fin r → ZMod p, MvPolynomial.eval x qB = B x x := by
      intro x
      dsimp only [qB]
      rw [map_sum]
      have hx : x = ∑ a : Fin r, x a • Pi.single a (1 : ZMod p) := by
        ext c; simp [Pi.single_apply]
      have hBxx : B x x = ∑ a : Fin r, ∑ b : Fin r, x a * x b * B (Pi.single a 1) (Pi.single b 1) := by
        calc B x x
            = B (∑ a : Fin r, x a • Pi.single a (1 : ZMod p)) x := by rw [← hx]
          _ = ∑ a : Fin r, x a * B (Pi.single a 1) x := by
              rw [map_sum, LinearMap.sum_apply]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = ∑ a : Fin r, ∑ b : Fin r, x a * x b * B (Pi.single a 1) (Pi.single b 1) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              calc x a * B (Pi.single a 1) x
                  = x a * B (Pi.single a 1) (∑ b : Fin r, x b • Pi.single b (1 : ZMod p)) := by rw [← hx]
                _ = ∑ b : Fin r, x a * x b * B (Pi.single a 1) (Pi.single b 1) := by
                    rw [map_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun b _ => ?_)
                    rw [map_smul, smul_eq_mul]; ring
      rw [hBxx]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
    have hqB_hom : qB.IsHomogeneous 2 := by
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have hXa : (MvPolynomial.X a : MvPolynomial (Fin r) (ZMod p)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ a
      have hXb : (MvPolynomial.X b : MvPolynomial (Fin r) (ZMod p)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ b
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin r) (B (Pi.single a 1) (Pi.single b 1))).mul
        (hXa.mul hXb)
    have hqB_ne : qB ≠ 0 := by
      intro h0
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by
        intro heq
        have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      have heval : MvPolynomial.eval (v i0 + v i1) qB = 0 := by rw [h0, map_zero]
      rw [hqB_eval] at heval
      have hexp : B (v i0 + v i1) (v i0 + v i1) = 2 * B (v i0) (v i1) := by
        simp only [map_add, LinearMap.add_apply, hiso i0, hiso i1, zero_add, add_zero, hB_symm (v i1) (v i0)]
        ring
      rw [hexp] at heval
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
        have := Nat.le_of_dvd (by decide) hd
        omega
      exact hoff i0 i1 hne01 ((mul_eq_zero.mp heval).resolve_left h2ne)
    let Vhi := MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) (p - 1)
    let Vlo := MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) (p - 3)
    have : Module.Finite (ZMod p) Vhi :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin r) (ZMod p) (p - 1))
    have : Module.Finite (ZMod p) Vlo :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin r) (ZMod p) (p - 3))
    let mulQ : Vlo →ₗ[ZMod p] Vhi :=
      { toFun := fun g => ⟨qB * g.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hg : g.1.IsHomogeneous (p - 3) := g.2
          have hdeg : 2 + (p - 3) = p - 1 := by omega
          rw [← hdeg]
          exact hqB_hom.mul hg⟩
        map_add' := fun g1 g2 => Subtype.ext (mul_add qB g1.1 g2.1)
        map_smul' := fun c g => Subtype.ext (by simp) }
    have hmulQ_inj : Function.Injective mulQ := by
      intro g1 g2 heq
      have h1 : qB * g1.1 = qB * g2.1 := congrArg Subtype.val heq
      exact Subtype.ext (mul_left_cancel₀ hqB_ne h1)
    let I_sub : Submodule (ZMod p) Vhi := LinearMap.range mulQ
    have hI_dim : Module.finrank (ZMod p) I_sub = (r + p - 4).choose (p - 3) := by
      have h1 : Module.finrank (ZMod p) I_sub = Module.finrank (ZMod p) Vlo :=
        LinearMap.finrank_range_of_inj hmulQ_inj
      rw [h1]
      dsimp only [Vlo]
      rw [mvPolynomial_homogeneous_finrank (ZMod p) hr (p - 3)]
      congr 1; omega
    have hVhi_dim : Module.finrank (ZMod p) Vhi = (r + p - 2).choose (p - 1) := by
      dsimp only [Vhi]
      rw [mvPolynomial_homogeneous_finrank (ZMod p) hr (p - 1)]
      congr 1; omega
    let evHi : Vhi →ₗ[ZMod p] (Fin n → ZMod p) := ev.comp Vhi.subtype
    have hI_le_ker : I_sub ≤ LinearMap.ker evHi := by
      rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      ext i
      simp only [evHi, LinearMap.comp_apply, Submodule.coe_subtype, ev, LinearMap.coe_mk,
        AddHom.coe_mk, mulQ, map_mul, hqB_eval, hiso i, zero_mul, Pi.zero_apply]
    let evQuot : (Vhi ⧸ I_sub) →ₗ[ZMod p] (Fin n → ZMod p) := I_sub.liftQ evHi hI_le_ker
    have hrange_le : LinearMap.range (Matrix.toLin' (matJSubI p n)) ≤ LinearMap.range evQuot := by
      rintro y ⟨c, rfl⟩
      have hmem : ∑ k : Fin n, c k • fk k ∈ Vhi :=
        Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hfk_hom k))
      refine ⟨Submodule.Quotient.mk ⟨∑ k : Fin n, c k • fk k, hmem⟩, ?_⟩
      ext i
      simp only [evQuot, Submodule.liftQ_apply, evHi, LinearMap.comp_apply, Submodule.coe_subtype,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hfk_eval i k, mul_comm]
    have hquot_dim : Module.finrank (ZMod p) (Vhi ⧸ I_sub) =
        (r + p - 2).choose (p - 1) - (r + p - 4).choose (p - 3) := by
      have hadd := Submodule.finrank_quotient_add_finrank I_sub
      rw [hVhi_dim, hI_dim] at hadd
      omega
    calc (matJSubI p n).rank
        = Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (matJSubI p n))) := rfl
      _ ≤ Module.finrank (ZMod p) (LinearMap.range evQuot) := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank (ZMod p) (Vhi ⧸ I_sub) := LinearMap.finrank_range_le evQuot
      _ = (r + p - 2).choose (p - 1) - (r + p - 4).choose (p - 3) := hquot_dim

/-- **Sharp Mod-$p$ Isotropic Harmonic Polynomial Quotient Bound:**
`n ≤ sharpModPBound r p` (i.e., `D_{r,p} + 1` if `p ∣ D_{r,p}`, and `D_{r,p}` otherwise). -/
theorem harmonic_quotient_sharp_bound_zmod
    {p r n : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hB_symm : ∀ x y, B x y = B y x)
    (v : Fin n → Fin r → ZMod p)
    (hiso : ∀ i, B (v i) (v i) = 0)
    (hoff : ∀ i j, i ≠ j → B (v i) (v j) ≠ 0) :
    n ≤ sharpModPBound r p := by
  by_cases hn2 : n < 2
  · unfold sharpModPBound harmonicDim
    by_cases hp2 : p = 2
    · subst hp2; simp only [↓reduceIte]; split_ifs <;> omega
    · simp only [hp2, ↓reduceIte]
      by_cases hr1 : r = 1
      · subst hr1
        have h1 : (1 + p - 2).choose (p - 1) = 1 := by
          rw [show 1 + p - 2 = p - 1 by have := (Fact.out : p.Prime).two_le; omega, Nat.choose_self]
        have h2 : (1 + p - 4).choose (p - 3) = 1 := by
          have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
          rw [show 1 + p - 4 = p - 3 by omega, Nat.choose_self]
        rw [h1, h2, Nat.sub_self, if_pos (dvd_zero p)]
        omega
      · have hr2 : 2 ≤ r := by omega
        have hdim2 : 1 ≤ (r + p - 2).choose (p - 1) - (r + p - 4).choose (p - 3) := by
          have h1 : harmonicDim 1 p = 0 := by
            unfold harmonicDim; simp only [hp2, ↓reduceIte]
            have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
            rw [show 1 + p - 2 = p - 1 by omega, show 1 + p - 4 = p - 3 by omega,
              Nat.choose_self, Nat.choose_self, Nat.sub_self]
          have hlt : harmonicDim 1 p < harmonicDim r p := harmonicDim_strictMono (le_refl 1) (by omega)
          unfold harmonicDim at hlt
          simp only [hp2, ↓reduceIte] at hlt
          omega
        split_ifs <;> omega
  · push Not at hn2
    have hrk_le := harmonic_quotient_rank_le_zmod hr hn2 B hB_symm v hiso hoff
    have hrk_eq := rank_J_sub_I_zmod p n (by omega)
    rw [hrk_eq] at hrk_le
    unfold sharpModPBound
    by_cases hdvd_D : p ∣ harmonicDim r p
    · rw [if_pos hdvd_D]
      by_cases hdvd_n : p ∣ (n - 1)
      · rw [if_pos hdvd_n] at hrk_le; omega
      · rw [if_neg hdvd_n] at hrk_le; omega
    · rw [if_neg hdvd_D]
      by_cases hdvd_n : p ∣ (n - 1)
      · rw [if_pos hdvd_n] at hrk_le
        by_cases hne : n = harmonicDim r p + 1
        · exfalso
          have : n - 1 = harmonicDim r p := by omega
          rw [this] at hdvd_n
          exact hdvd_D hdvd_n
        · omega
      · rw [if_neg hdvd_n] at hrk_le; omega

/-- **Uniform Mod-$p$ Isotropic Harmonic Polynomial Quotient Bound:** `n ≤ harmonicDim r p + 1`. -/
theorem harmonic_quotient_bound_zmod
    {p r n : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hB_symm : ∀ x y, B x y = B y x)
    (v : Fin n → Fin r → ZMod p)
    (hiso : ∀ i, B (v i) (v i) = 0)
    (hoff : ∀ i j, i ≠ j → B (v i) (v j) ≠ 0) :
    n ≤ harmonicDim r p + 1 := by
  have h := harmonic_quotient_sharp_bound_zmod hr B hB_symm v hiso hoff
  unfold sharpModPBound at h
  split_ifs at h <;> omega

/-- **Mod-$p$ Conic Cap in Dimension `r ≤ 3`:**
For any odd prime `p`, any symmetric bilinear form `B` on `F_p^r` (`1 ≤ r ≤ 3`), and any
isotropic pairwise non-orthogonal vectors `v_1, ..., v_n`, we have `n ≤ p + 1`. -/
theorem conic_bound_dim3_zmod
    {p r n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (B : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hB_symm : ∀ x y, B x y = B y x)
    (v : Fin n → Fin r → ZMod p)
    (hiso : ∀ i, B (v i) (v i) = 0)
    (hoff : ∀ i j, i ≠ j → B (v i) (v j) ≠ 0) :
    n ≤ p + 1 := by
  have hp_prime : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have := Nat.le_of_dvd (by decide) hd
    have := hp_prime.two_le
    omega
  by_cases hn2 : n ≤ 2
  · have := hp_prime.two_le; omega
  push Not at hn2
  -- Pick the first two vectors v0, v1 spanning a nondegenerate hyperbolic plane H.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let α : ZMod p := B (v i0) (v i1)
  have hα : α ≠ 0 := hoff i0 i1 h01
  -- Project any x orthogonal to H: proj(x) = x - (B(x, v1)/α) v0 - (B(x, v0)/α) v1.
  let proj : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun x => x - (B x (v i1) / α) • v i0 - (B x (v i0) / α) • v i1
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul,
          RingHom.id_apply, smul_sub] }
  have hproj_orth0 : ∀ x, B (proj x) (v i0) = 0 := by
    intro x
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hiso i0, mul_zero, sub_zero, hB_symm (v i1) (v i0)]
    change B x (v i0) - B x (v i0) / α * α = 0
    rw [div_mul_cancel₀ _ hα, sub_self]
  have hproj_orth1 : ∀ x, B (proj x) (v i1) = 0 := by
    intro x
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hiso i1, mul_zero, sub_zero]
    change B x (v i1) - B x (v i1) / α * α = 0
    rw [div_mul_cancel₀ _ hα, sub_self]
  have hproj_v0 : proj (v i0) = 0 := by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, hiso i0, zero_div, zero_smul, sub_zero]
    change v i0 - (α / α) • v i0 = 0
    rw [div_self hα, one_smul, sub_self]
  have hproj_v1 : proj (v i1) = 0 := by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, hiso i1, zero_div, zero_smul, sub_zero,
      hB_symm (v i1) (v i0)]
    change v i1 - (α / α) • v i1 = 0
    rw [div_self hα, one_smul, sub_self]
  -- Linear independence of {v i0, v i1} forces finrank (range proj) ≤ r - 2 ≤ 1.
  have hli01 : LinearIndependent (ZMod p) ![v i0, v i1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : B (∑ k : Fin 2, c k • ![v i0, v i1] k) (v i1) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    have h1 : B (∑ k : Fin 2, c k • ![v i0, v i1] k) (v i0) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hiso i0, hiso i1, mul_zero,
      add_zero, zero_add, hB_symm (v i1) (v i0)] at h0 h1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hα
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hα
    intro k; fin_cases k
    · exact hc0
    · exact hc1
  have hH_le_ker : Submodule.span (ZMod p) (Set.range ![v i0, v i1]) ≤ LinearMap.ker proj := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    fin_cases k
    · exact hproj_v0
    · exact hproj_v1
  have hker_ge : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker proj) := by
    calc 2 = Fintype.card (Fin 2) := by simp
      _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range ![v i0, v i1])) :=
          (finrank_span_eq_card hli01).symm
      _ ≤ Module.finrank (ZMod p) (LinearMap.ker proj) := Submodule.finrank_mono hH_le_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  have hdom : Module.finrank (ZMod p) (Fin r → ZMod p) = r := by simp
  rw [hdom] at hrn
  have hrange_le1 : Module.finrank (ZMod p) (LinearMap.range proj) ≤ 1 := by omega
  -- Pick a third vector i2 (since n > 2) and show w = proj (v i2) is nonzero and spans range proj.
  let i2 : Fin n := ⟨2, by omega⟩
  have h20 : i2 ≠ i0 := by intro h; have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have h21 : i2 ≠ i1 := by intro h; have : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  have hproj_norm : ∀ i : Fin n,
      B (proj (v i)) (proj (v i)) = -2 * B (v i) (v i1) * B (v i) (v i0) / α := by
    intro i
    have hvi : v i = proj (v i) + (B (v i) (v i1) / α) • v i0 + (B (v i) (v i0) / α) • v i1 := by
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]; abel
    have h0 : B (v i) (v i) = 0 := hiso i
    conv_lhs at h0 => rw [hvi]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hproj_orth0, hproj_orth1, hB_symm (v i0) (proj (v i)), hB_symm (v i1) (proj (v i)),
      hB_symm (v i1) (v i0), hiso i0, hiso i1, mul_zero, add_zero, zero_add] at h0
    change B (proj (v i)) (proj (v i)) + B (v i) (v i1) / α * (B (v i) (v i0) / α * α) +
        B (v i) (v i0) / α * (B (v i) (v i1) / α * α) = 0 at h0
    rw [div_mul_cancel₀ _ hα, div_mul_cancel₀ _ hα] at h0
    have heq : B (proj (v i)) (proj (v i)) =
        -(B (v i) (v i1) / α * B (v i) (v i0) + B (v i) (v i0) / α * B (v i) (v i1)) :=
      eq_neg_of_add_eq_zero_left (by linear_combination h0)
    rw [heq]; ring
  have hw_B_ne : B (proj (v i2)) (proj (v i2)) ≠ 0 := by
    rw [hproj_norm i2]
    have hnum : (-2 : ZMod p) * B (v i2) (v i1) * B (v i2) (v i0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) (hoff i2 i1 h21)) (hoff i2 i0 h20)
    exact div_ne_zero hnum hα
  let w : Fin r → ZMod p := proj (v i2)
  have hw_ne : w ≠ 0 := by
    intro h0; rw [show proj (v i2) = 0 from h0, map_zero] at hw_B_ne
    exact hw_B_ne rfl
  have hspan_w : Submodule.span (ZMod p) {w} = LinearMap.range proj := by
    have hle : Submodule.span (ZMod p) {w} ≤ LinearMap.range proj := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨v i2, rfl⟩
    have hdim_w : Module.finrank (ZMod p) (Submodule.span (ZMod p) {w}) = 1 :=
      finrank_span_singleton hw_ne
    have hdim_eq : Module.finrank (ZMod p) (Submodule.span (ZMod p) {w}) =
        Module.finrank (ZMod p) (LinearMap.range proj) := by
      have := Submodule.finrank_mono hle
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  -- Every v_i for i ≠ i0, i1 has proj(v_i) = c_i • w with c_i ≠ 0, and ratio c_i / B(v_i, v_i1) is injective!
  have hproj_c : ∀ i : Fin n, ∃ c : ZMod p, proj (v i) = c • w := by
    intro i
    have hmem : proj (v i) ∈ Submodule.span (ZMod p) {w} := by
      rw [hspan_w]; exact ⟨v i, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose c_fn hc_fn using hproj_c
  -- Map each i ∈ Fin n \ {i0, i1} to t(i) = c_fn i / B(v i, v i1) ∈ (ZMod p) \ {0}, and show injectivity!
  let S : Finset (Fin n) := (Finset.univ.erase i0).erase i1
  let f : Fin n → ZMod p := fun i => c_fn i / B (v i) (v i1)
  have hf_ne0 : ∀ i ∈ S, f i ≠ 0 := by
    intro i hi
    have hi1 : i ≠ i1 := Finset.ne_of_mem_erase hi
    have hi0 : i ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hBi_ne : B (proj (v i)) (proj (v i)) ≠ 0 := by
      rw [hproj_norm i]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) (hoff i i1 hi1)) (hoff i i0 hi0)) hα
    have hc_ne : c_fn i ≠ 0 := by
      intro hc0
      rw [hc_fn i, hc0, zero_smul, map_zero] at hBi_ne
      exact hBi_ne rfl
    exact div_ne_zero hc_ne (hoff i i1 hi1)
  have hf_inj : Set.InjOn f (S : Set (Fin n)) := by
    intro i hi j hj hfeq
    by_contra hij
    have hi1 : i ≠ i1 := Finset.ne_of_mem_erase hi
    have hi0 : i ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hj1 : j ≠ i1 := Finset.ne_of_mem_erase hj
    have hj0 : j ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hbi1 : B (v i) (v i1) ≠ 0 := hoff i i1 hi1
    have hbj1 : B (v j) (v i1) ≠ 0 := hoff j i1 hj1
    -- From f i = f j, c_i / B(v_i, v_1) = c_j / B(v_j, v_1) =: t.
    -- Also from hproj_norm: B(v_i, v_0) / B(v_i, v_1) = - α * B(w, w) / 2 * (f i)^2!
    have hratio : ∀ k : Fin n, B (v k) (v i1) ≠ 0 →
        B (v k) (v i0) / B (v k) (v i1) = -(α * B w w / 2) * (f k) ^ 2 := by
      intro k hbk1
      have h1 := hproj_norm k
      rw [hc_fn k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
      dsimp only [f]
      field_simp [hα, h2ne, hbk1] at h1 ⊢
      linear_combination h1
    have hrat_eq : B (v i) (v i0) / B (v i) (v i1) = B (v j) (v i0) / B (v j) (v i1) := by
      rw [hratio i hbi1, hratio j hbj1, hfeq]
    -- Therefore (1 / B(v_i, v_1)) • v_i = (1 / B(v_j, v_1)) • v_j!
    have hv_eq : (B (v i) (v i1))⁻¹ • v i = (B (v j) (v i1))⁻¹ • v j := by
      have hvi : v i = c_fn i • w + (B (v i) (v i1) / α) • v i0 + (B (v i) (v i0) / α) • v i1 := by
        rw [← hc_fn i]; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]; abel
      have hvj : v j = c_fn j • w + (B (v j) (v i1) / α) • v i0 + (B (v j) (v i0) / α) • v i1 := by
        rw [← hc_fn j]; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]; abel
      have h1 : (B (v i) (v i1))⁻¹ * c_fn i = (B (v j) (v i1))⁻¹ * c_fn j := by
        have := hfeq; dsimp only [f] at this; field_simp [hbi1, hbj1] at this ⊢; exact this
      have h2 : (B (v i) (v i1))⁻¹ * (B (v i) (v i1) / α) = (B (v j) (v i1))⁻¹ * (B (v j) (v i1) / α) := by
        field_simp [hbi1, hbj1, hα]
      have h3 : (B (v i) (v i1))⁻¹ * (B (v i) (v i0) / α) = (B (v j) (v i1))⁻¹ * (B (v j) (v i0) / α) := by
        have := hrat_eq; field_simp [hbi1, hbj1, hα] at this ⊢; exact this
      calc (B (v i) (v i1))⁻¹ • v i
          = (B (v i) (v i1))⁻¹ • (c_fn i • w + (B (v i) (v i1) / α) • v i0 + (B (v i) (v i0) / α) • v i1) :=
              congrArg _ hvi
        _ = ((B (v i) (v i1))⁻¹ * c_fn i) • w + ((B (v i) (v i1))⁻¹ * (B (v i) (v i1) / α)) • v i0 +
              ((B (v i) (v i1))⁻¹ * (B (v i) (v i0) / α)) • v i1 := by simp only [smul_add, smul_smul]
        _ = ((B (v j) (v i1))⁻¹ * c_fn j) • w + ((B (v j) (v i1))⁻¹ * (B (v j) (v i1) / α)) • v i0 +
              ((B (v j) (v i1))⁻¹ * (B (v j) (v i0) / α)) • v i1 := by rw [h1, h2, h3]
        _ = (B (v j) (v i1))⁻¹ • (c_fn j • w + (B (v j) (v i1) / α) • v i0 + (B (v j) (v i0) / α) • v i1) := by
              simp only [smul_add, smul_smul]
        _ = (B (v j) (v i1))⁻¹ • v j := congrArg _ hvj.symm
    -- Hence B(v_i, v_j) = (B(v_i, v_1) / B(v_j, v_1)) * B(v_j, v_j) = 0, contradiction!
    have hBij : B ((B (v i) (v i1))⁻¹ • v i) (v j) = 0 := by
      rw [hv_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hiso j, mul_zero]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hBij
    exact hoff i j hij ((mul_eq_zero.mp hBij).resolve_left (inv_ne_zero hbi1))
  have himg_sub : S.image f ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact Finset.mem_erase.mpr ⟨hf_ne0 i hi, Finset.mem_univ _⟩
  have hcard_S : S.card ≤ p - 1 := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ.erase (0 : ZMod p)).card := Finset.card_le_card himg_sub
      _ = p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hcard_S_eq : S.card = n - 2 := by
    have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  omega

end PadicEquiangular
