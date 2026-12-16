import Solution
import Headline

/-!
# Standard-Axiom Audit Target

Run `lake env lean PadicEquiangular/VerifyAxioms.lean` to inspect the axioms
used by every Table-A comparator theorem, Table-B prerequisite, and Headline corollary.
-/

-- Table A: 14 Original Comparator-Checked Theorems & Propositions
#print axioms PadicEquiangular.regime1_gram_mod_p_identity_forces_le_dim
#print axioms PadicEquiangular.regime1_sharp_positive_gamma
#print axioms PadicEquiangular.regime2_rationalCircle_equiangular_continuum
#print axioms PadicEquiangular.regime2_def23_compliant_odd_prime
#print axioms PadicEquiangular.regime2_def23_compliant_p2_dim3
#print axioms PadicEquiangular.regime2_def23_compliant_p2_dim2
#print axioms PadicEquiangular.harmonic_quotient_sharp_bound_zmod
#print axioms PadicEquiangular.regime3_sharp_mod_p_gerzon_bound
#print axioms PadicEquiangular.regime3_dim2_p_mod4_eq3_impossible
#print axioms PadicEquiangular.regime3_dim2_sharp_p_mod4_eq1
#print axioms PadicEquiangular.regime3_dim3_odd_prime_bound
#print axioms PadicEquiangular.regime3_dim3_sharp_all_odd_primes
#print axioms PadicEquiangular.regime3_witness_q3_d3_n4
#print axioms PadicEquiangular.regime3_witness_q5_d3_n6

-- Table B: Known / Classical Prerequisites Formalized for Completeness
#print axioms PadicEquiangular.krishna_van_lint_seidel_relative_bound
#print axioms PadicEquiangular.conic_bound_dim3_zmod

-- Headline Wrapper-Free Elementary Corollaries
#print axioms PadicEquiangular.Headline.elementary_regime1_cap
#print axioms PadicEquiangular.Headline.elementary_regime2_continuum
#print axioms PadicEquiangular.Headline.elementary_regime3_gerzon_p3
#print axioms PadicEquiangular.Headline.elementary_regime3_dim3_exact_max
