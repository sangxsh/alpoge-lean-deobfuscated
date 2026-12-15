"""Build and audit rational abc, optionally comparing the original project 11 statements."""
import argparse
import csv
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

# Audit the conditional reductions and their independent inputs, including
# the separate family in the second projection of P.M29792.
AUDIT = """
open RationalAbcReading

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``abc_and_logGap_of_prime_selection, ``factorization_data, ``intermediateScaleBound,
      ``WeightedCount.weighted_dimension_bound, ``WeightedCount.certificate_scale_balance,
      ``WeightedCount.polynomial_with_support, ``Auxiliary.auxiliary_polynomial,
      ``Elimination.divisor_preserves_support, ``Elimination.polynomial_dependence,
      ``Elimination.reduce_subspace_preserving_image, ``Elimination.unique_box_remainder,
      ``Elimination.weighted_remainder_bound,
      ``Elimination.filtration_mono, ``Elimination.filtration_mul,
      ``Elimination.generators_le_filtration, ``Elimination.map_mem_filtration,
      ``Elimination.monic_relation_of_filtration,
      ``Elimination.eliminate_variable_from_pair, ``Elimination.reduce_ideal_powers,
      ``Elimination.descend_from_ideal_power, ``Elimination.ideal_power_descent,
      ``Elimination.extract_irreducible_factor,
      ``Elimination.one_slot_grid_vanishing,
      ``Elimination.dvd_exponent_of_pderiv_zero, ``Elimination.exists_frobenius_root_of_dvd_exponents,
      ``Elimination.irreducible_has_nonzero_partial,
      ``Elimination.homogeneous_lift_from_level_zero,
      ``Elimination.coeff_restrictToCoordinate, ``Elimination.prime_nsmul_singleCoordinateFamily,
      ``Elimination.eval_singleCoordinate_expand, ``Elimination.multiplicative_eval_nsmul,
      ``Elimination.coeff_prime_shift, ``Elimination.eval_above_depth,
      ``Elimination.derivative_preserves_closed_support, ``Elimination.additionCarry_mem,
      ``Elimination.weighted_simplex_lower_bound, ``Elimination.weighted_simplex_upper_bound,
      ``Elimination.finite_weight_sublevel,
      ``Elimination.slice_commutes_with_translation,
      ``Elimination.WittMultiplicativePolynomial.coeff_frobenius_shift,
      ``Elimination.WittMultiplicativePolynomial.coeff_top_frobenius_zero,
      ``Elimination.one_slot_zero_criterion_of_reduction, ``Elimination.one_slot_zero_criterion,
      ``Elimination.translate_derivative, ``Membership.indexWeight_mono,
      ``Certificates.weight_of_derivative_term, ``Elimination.derivative_vanishingAt,
      ``Elimination.derivative_pow_mem_slot_span,
      ``Elimination.derivative_map_ringHom,
      ``Elimination.first_derivative_variable,
      ``Elimination.first_derivative_partial_sum,
      ``Elimination.partial_zero_of_first_derivatives_zero,
      ``Elimination.frobeniusFamily_integer, ``Elimination.frobeniusFamily_sub,
      ``Elimination.frobeniusFamily_coeff, ``Elimination.frobeniusFamily_weight,
      ``Elimination.map_integer_aeval, ``Elimination.integer_witt_aeval,
      ``Elimination.grid_scaled_slot_sum, ``Elimination.grid_digit_weight_sum,
      ``Elimination.grid_substitution_eval, ``Elimination.grid_substitution_weight,
      ``Membership.intCast_degreeBound, ``Membership.weight_of_totalDegree,
      ``Elimination.variable_mem_coordinateComplement,
      ``Elimination.isolateCoordinate_X_self,
      ``Elimination.isolateCoordinate_X_other,
      ``Elimination.isolateCoordinate_complement,
      ``Elimination.restoreCoordinate_X,
      ``Elimination.restoreCoordinate_C,
      ``Elimination.restore_isolateCoordinate,
      ``Elimination.isolate_restoreCoordinate,
      ``Elimination.isolateCoordinate_pderiv,
      ``Elimination.monomial_erase_mem_coordinateComplement,
      ``Elimination.isolateCoordinate_monomial,
      ``Elimination.indexWeight_single_weighted,
      ``Elimination.monomial_mem_exactWeight_of_eq,
      ``Elimination.prod_mem_exactWeight,
      ``Elimination.det_mem_exactWeight,
      ``Elimination.isolateCoordinate_coeff_exactWeight,
      ``Elimination.le_saturation,
      ``Elimination.mem_saturation_of_smul,
      ``Elimination.exists_dependent_iterate,
      ``Elimination.iterate_mem_saturation,
      ``Elimination.card_le_of_mem_saturation,
      ``Elimination.PolynomialDerivationPreservesDegree.smul,
      ``Elimination.PolynomialDerivationPreservesDegree.natDegree_X_pow_le,
      ``Elimination.PolynomialDerivationPreservesDegree.natDegree_le,
      ``Elimination.PolynomialDerivationPreservesDegree.iterate_natDegree_le,
      ``Elimination.sum_smul_eq_coeff_matrix,
      ``Elimination.det_mem_iterate_span,
      ``Elimination.linearIndependent_derivative_iterates,
      ``Elimination.PolynomialDerivationPreservesDegree.linearIndependent_iterates,
      ``Elimination.PolynomialDerivationPreservesDegree.det_ne_zero,
      ``Elimination.translation_on_complement, ``Elimination.weight_mapDomain,
      ``Elimination.power_bound_for_closed_support,
      ``Elimination.witt_derivative_commute,
      ``Elimination.monomial_derivative_integer_coefficient,
      ``Elimination.integer_derivative_coefficient_degree,
      ``Elimination.integer_derivative_coefficient_symmetry,
      ``Elimination.derivative_coeff_integer_sum,
      ``Elimination.eval_polynomial_sum,
      ``Elimination.derivative_eigen_of_witt_multiplicativity,
      ``Elimination.witt_multiplicativity_of_derivative_eigen,
      ``Elimination.integer_derivative_sum_mem,
      ``Elimination.eval_monomial_map_family,
      ``Elimination.eval_zero_family_constantCoeff,
      ``Elimination.polynomial_eq_of_witt_evaluations,
      ``Elimination.coeff_dualCoefficientPolynomial,
      ``Elimination.support_dualCoefficientPolynomial,
      ``Elimination.eval_dualCoefficientPolynomial,
      ``Elimination.mapFamily_algebraMap_self,
      ``Elimination.exists_coefficient_polynomial,
      ``Elimination.translate_dualCoefficientPolynomial,
      ``Elimination.derivative_dualCoefficientPolynomial,
      ``Elimination.operator_representation_convolution,
      ``Elimination.product_weight_extremes, ``Elimination.ideal_power_derivative_bound,
      ``LocalEstimate.explicit_height_bounds, ``LocalEstimate.scale_inequalities,
      ``LocalEstimate.choose_local_parameters, ``LocalEstimate.gaussianPairs_eq_withDensity,
      ``LocalEstimate.second_coordinate_tail, ``LocalEstimate.slab_measure_bound,
      ``LocalEstimate.box_measure_bounds, ``LocalEstimate.uniform_shift_cost,
      ``LocalEstimate.support_translate, ``LocalEstimate.translatedWeightAbove_eq,
      ``LocalEstimate.local_division, ``LocalEstimate.congruent_point_mono,
      ``LocalEstimate.transfer_congruent_points,
      ``LocalEstimate.finite_truncatedSpace, ``LocalEstimate.finrank_le_gain,
      ``LocalEstimate.point_in_translated_span, ``LocalEstimate.cancel_mem_dualWeightAtLeast,
      ``LocalEstimate.point_pairing_eq_zero, ``LocalEstimate.weight_pairing_eq_zero,
      ``LocalEstimate.cutoffConstraints_le, ``LocalEstimate.lift_length_bounds,
      ``LocalEstimate.action_sub_mem, ``LocalEstimate.pair_action,
      ``LocalEstimate.coefficientPolynomial_support, ``LocalEstimate.pair_grid_eq_zero,
      ``LocalEstimate.pair_constraints_eq_zero, ``LocalEstimate.projection_cutoffs,
      ``LocalEstimate.low_weight_projection_vanishes,
      ``LocalEstimate.GridAction.supported_monomial,
      ``LocalEstimate.GridAction.nilpotent_of_constant_zero,
      ``LocalEstimate.monomial_shift_and_units,
      ``Certificates.certificate_from_balance, ``Certificates.certificates_of_elimination,
      ``abc_and_logGap_of_elimination, ``WeightedPoint.polynomial_bounds,
      ``WeightedPoint.point_and_weights, ``WeightedPoint.prime_avoiding_bc,
      ``WeightedPoint.radical_bound, ``abc_and_logGap_of_second_stage,
      ``UniformTransfer.extended_size_bounds, ``UniformTransfer.uniform_transfer,
      ``Preliminary.terminal_reduction,
      ``Preliminary.product_cutoff, ``Preliminary.product_weights,
      ``Preliminary.product_reduction, ``Preliminary.product_extension,
      ``Preliminary.terminal_of_transfers, ``Preliminary.factor_transfer,
      ``Preliminary.copy_transfer, ``Preliminary.relation_transfer,
      ``Preliminary.terminal_vanishing, ``Preliminary.local_reduction,
      ``Preliminary.preliminary_transfer_of_grid, ``Preliminary.uniform_prime_selection_of_grids,
      ``Preliminary.uniform_local_selection, ``Preliminary.uniform_prime_selection_of_rules,
      ``Preliminary.explicit_raw_rule_estimate,
      ``Preliminary.discretize, ``Preliminary.evaluation_bound, ``Preliminary.expanded_representative,
      ``Preliminary.expanded_admissibility, ``Preliminary.stage_systems_well_formed,
      ``Preliminary.stage_separated, ``Preliminary.fixed_reduction,
      ``Preliminary.localBounds_of_exponent, ``Preliminary.minimum_grid_extension,
      ``Preliminary.uniform_preliminary_selection, ``Preliminary.uniform_prime_selection_of_local,
      ``UniformTransfer.uniform_prime_selection,
      ``Membership.factors, ``Membership.first_stage, ``Membership.second_stage,
      ``Membership.radical_bound_from_certificate, ``abc_and_logGap_of_elimination_and_selection,
      ``abc_and_logGap_of_first_stage] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
    Lean.logInfo m!"{decl} uses {axioms}"
"""

COMPARE_WEIGHTS = """
open w439130.w286904

example : w930770 := WeightedCount.mean_lower_bound
example : w888298 := WeightedCount.tail_bound
example : w305050 := WeightedCount.excess_of_tail
example : w251090 := WeightedCount.dimension_of_mean_and_excess
example : w430389 := WeightedCount.weighted_dimension_bound
example : w576128 := WeightedCount.certificate_scale_balance
example : w387725 := WeightedCount.Support.polynomial_of_dimension
example : w380513 := WeightedCount.Support.frame_weights
example : w362693 := WeightedCount.Support.substitution_support
example : w811957 := WeightedCount.polynomial_with_support
example : w441839 := Auxiliary.support_to_divisibility
example : w397761 := Auxiliary.derivative_divisibility
example : w260038 := Auxiliary.support_to_vanishing
example : w506519 := Auxiliary.auxiliary_polynomial
example : w917105 := Certificates.family_from_elimination
example : w439130.w564828.w265599 := Certificates.certificate_of_elimination
example : w439130.w846084.w711835 → w439130.w564828.w834351 := Certificates.certificate_from_balance
example : w439130.w846084.w711835 → w439130.w616844 4 w671148 w995894 :=
  Certificates.certificates_of_elimination

example : w439130.w564828.w475321 := factorization_data
example : w439130.w564828.w881079 := WeightedPoint.polynomial_bounds
example : w439130.w564828.w232470 := WeightedPoint.point_and_weights_of_factorization
example : w439130.w564828.w177155 := WeightedPoint.point_and_weights
-- Compare the recursive definitions before evaluating either recursion.
set_option smartUnfolding false in
example : @w439130.null = @WeightedPoint.nullFiltration := rfl
set_option smartUnfolding false in
example : @w439130.v285448 = @PrimeSelection WeightedPoint.terminalVanishing := rfl
example : w439130.w564828.w001040 := WeightedPoint.radical_bound_of_membership
example : w439130.w564828.w747859 → w439130.w564828.w466079 := WeightedPoint.radical_bound

example : w439130.w564828.w898583 := Membership.factors
example : w439130.w564828.w996287 := Membership.first_stage
example : w439130.w564828.w747859 := Membership.second_stage
example : w439130.w564828.w466079 := Membership.radical_bound_from_certificate
-- Compare each membership predicate and reduction with the original directly.
example : @w439130.w564828.w392405 = @Membership.embedTwoVariables := rfl
example : w439130.w564828.w909268 = Membership.WeightTransferSpec := rfl
example : w439130.w564828.w596553 = Membership.FactorSubstitution := rfl
example : w439130.w564828.w141026 = Membership.SubstitutionWeightBounds := rfl
example : w439130.w564828.w898583 = Membership.FactorMembership := rfl
example : w439130.w564828.w996287 = Membership.FirstStageMembership := rfl
example : w439130.w564828.w650546 = Membership.FactorMembershipReduction := rfl
example : w439130.w564828.w167634 = Membership.FirstStageImplication := rfl
example : w439130.w564828.w257367 = Membership.SecondStageReduction := rfl
example : w439130.w564828.w909268 := Membership.weight_transfer
example : w439130.w564828.w596553 := Membership.coordinate_substitution
example : w439130.w564828.w141026 := Membership.substitution_weights
example : w439130.w564828.w650546 := Membership.factor_membership
example : w439130.w564828.w167634 := Membership.first_stage_membership
example : w439130.w564828.w257367 := Membership.second_stage_membership
"""

COMPARE_ABC = """
set_option smartUnfolding false in
example : AbcInequalityRationals.AbcStatement.naturalRadical = naturalRadical ∧
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt = NaturalInequalityAt ∧
    AbcInequalityRationals.AbcStatement.tower = tower ∧
    AbcInequalityRationals.AbcStatement.AbcInequality = AbcInequality ∧
    AbcInequalityRationals.Statement = AbcInequality :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_prime_selection V build deduce uniform

example (V : PrimeVanishing) (eliminate : w439130.w846084.w711835)
    (deduce : LogBoundFromCertificate w439130.w564828.w838412 (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination V eliminate deduce uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (member : w439130.w564828.w747859)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_second_stage eliminate member uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection eliminate uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (first : w439130.w564828.w996287)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_first_stage eliminate first uniform
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over each of the two archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines. Keep the original line numbers for the map."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def coordinate_definitions(directory):
    """Shared definitions of the variables, derivatives and three test points."""
    return "\n".join([
        original(directory, "P.M36453", (7, 41), (43, 95), (106, 106)),
        original(directory, "P.M41727", (11, 11), (106, 106), (172, 172)),
        original(directory, "P.M57832", (12, 12), (20, 21), (138, 138)),
        original(directory, "P.M01690", (8, 31), (277, 277)),
    ])


def certificate_definitions(directory):
    """Original derivative ideal, lift, degree bound, elimination and family predicates."""
    return "\n".join([
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M18430", (3, 7), (13, 23), (34, 39), (47, 47)),
        original(directory, "P.M95527", (10, 10)),
        "open w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M95527", (57, 60), (106, 106)),
        original(directory, "P.M98778", (6, 7), (14, 14), (24, 24)),
    ])


def abc_certificate(directory):
    """Original certificate, prime selection and arithmetic implication for rational abc."""
    return "\n".join([
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M71087", (5, 5), (9, 9), (38, 38)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        original(directory, "P.M41697", (8, 117)),
    ])


def elimination_comparisons(directory):
    """Compare individual inputs to elimination, without assuming elimination itself."""
    return "\n".join([
        original(directory, "P.M90124", (3, 8), (10, 12), (14, 34), (36, 40), (42, 46), (52, 60), (70, 76), (78, 87), (89, 90), (92, 95), (99, 100), (102, 102)),
        original(directory, "P.M00775", (6, 10), (12, 13), (15, 20), (22, 32), (34, 41), (43, 46), (58, 62), (64, 68), (70, 81), (85, 86), (90, 90), (108, 108)),
        original(directory, "P.M72643").removeprefix("import Mathlib\n"),
        "namespace w357961.w560388.w846893\nopen MvPolynomial",
        original(directory, "P.M44118", (12, 12)),
        original(directory, "P.M44118", (233, 234)).replace("theorem w308340", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.derivative_map_ringHom f I Q",
        "end w357961.w560388.w846893",
        "open MvPolynomial",
        original(directory, "P.M04901", (6, 7), (10, 10), (89, 93), (188, 188)),
        # Compare original theorem headers, not the archived proof bodies.
        "section",
        original(directory, "P.M19582", (13, 13)),
        original(directory, "P.M19582", (15, 15)).replace("theorem w453686", "example").strip()
            + " RationalAbcReading.Elimination.finite_weight_sublevel hw T",
        original(directory, "P.M19582", (18, 20)).replace("theorem w574760", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.weighted_simplex_lower_bound hw hT",
        original(directory, "P.M19582", (26, 28)).replace("theorem v708517", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.weighted_simplex_upper_bound hw hT",
        "end",
        """
section
open w439130.w846084 RationalAbcReading.Elimination

example : @w048531 = @WeightedFiltration := rfl
example : @w781955 = @filtration_mono := rfl
example : @w475428 = @filtration_mul := rfl
example : @w938092 = @generators_le_filtration := rfl
example : @w418502 = @map_mem_filtration := rfl
example : @w063794 = @monic_relation_of_filtration := rfl

example : @v834387 = @DependenceBound := rfl
example : w898168 = PolynomialDependence := rfl
example : w068381 = SubspaceReduction := rfl
example : @w755146 = @BoxGenerators := rfl
example : w784897 = UniqueBoxRemainder := rfl
example : @w635421 = @NestedWeightBound := rfl
example : w708594 = WeightedRemainderBound := rfl
example : w212733 = DivisorPreservesSupport := rfl
example : w864461 = EliminateVariableFromPair := rfl
example : v760493 = IdealPowerGeneratorBound := rfl
example : w708268 = IdealPowerReduction := rfl
example : w805746 = IdealPowerDescent := rfl
example : w917975 = IdealPowerDescentFromReduction := rfl
example : @w379328 = @DerivativesInIdeal := rfl
example : w247159 = IdealPowerDerivativeBound := rfl
example : w144530 = ProductWeightExtremes := rfl

example : w898168 := polynomial_dependence
example : w068381 := reduce_subspace_preserving_image
example : w784897 := unique_box_remainder
example : w708594 := weighted_remainder_bound
example : w212733 := divisor_preserves_support
example : w864461 := eliminate_variable_from_pair
example : w708268 := reduce_ideal_powers
example : w917975 := descend_from_ideal_power
example : w805746 := ideal_power_descent
example : w247159 := ideal_power_derivative_bound
example : w144530 := product_weight_extremes
example : w457580 = IrreducibleFactorCriterion := rfl
example : w451583 = IrreducibleFactorFromExtremes := rfl
example : w451583 := extract_irreducible_factor
example : w401401 = OneSlotGridVanishing := rfl
example : w401401 := one_slot_grid_vanishing
example : @w520191 = @slotEmbed := rfl
example : w289575 = SliceCommutesWithTranslation := rfl
example : w289575 := slice_commutes_with_translation
example : w892680 = gridBound := rfl
example : w756646 = GridZeroCriterion := rfl
example : w470843 = LevelZeroReduction := rfl
example : w180373 = OneSlotCriterionReduction := rfl
example : w180373 := one_slot_zero_criterion_of_reduction
example (reduce : w470843) : w756646 1 := one_slot_zero_criterion reduce
section
open w357961.w560388.w846893
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
example (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    v159054 dep K y (D p K I Q) = D p K I (v159054 dep K y Q) :=
  translate_derivative y I Q
example {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : v174850 dep) :
    v957260 p ω a ≤ v957260 p ω' a := RationalAbcReading.Membership.indexWeight_mono h a
variable [Fintype ι] [DecidableEq ι] {Q : v129527 K dep} {ω : ι → ℝ} {γ : ℝ}
example {I a : v174850 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b - v957260 p ω I :=
  RationalAbcReading.Certificates.weight_of_derivative_term ha ω
example {y : w300491 p ι K} (I : v174850 dep) (h : Q ∈ w084218 dep K y ω γ) :
    D p K I Q ∈ w084218 dep K y ω (γ - v957260 p ω I) :=
  derivative_vanishingAt I h
end
-- Compare the actual Frobenius-adjusted substitution, not just a name.
example (p n d : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (ι : Type) (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) ℤ) :
    w357961.w560388.w846893.w600693.w596062 p n K dep Ξ =
      gridSubstitution p n K dep Ξ := rfl

section
open w357961.w560388.w846893
open w357961.w560388.w846893.w600693
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [CommRing K] [CharP K p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

example (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : v129527 K dep) :
    ev K _ (w664217 p K z) (ev K dep (w596062 p n K dep Ξ) R) =
      ev K dep (w664217 p K fun l => eval z (Ξ l)) R :=
  grid_substitution_eval hn z R
example (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀)
    {N : ℝ} {R : v129527 K dep} (hR : R ∈ w271546 p dep K 1 N) :
    ev K dep (w596062 p n K dep Ξ) R ∈ w271546 p _ K 1 (e₀ * N) :=
  grid_substitution_weight hn hΞ hR
end

example : @v696127 = @ClosedCoordinateSupport := rfl
example : w794885 = DerivativePreservesClosedSupport := rfl
example : w794885 := derivative_preserves_closed_support
example : @w548576 = @NaturalWeightBound := rfl
example : w479054 := by
  intro p _ K _ r n S hS
  obtain ⟨τ, hτ, hc⟩ := translation_on_complement p K r n S hS
  exact ⟨τ, ⟨hτ.base, hτ.lead, hτ.total⟩, hc⟩
example : @w472901 = @HasSupportedNonzero := rfl
example : w342158 = BoundedSupportedIdealPower := rfl
-- The original records differ from ComplementShift and EliminationData only by name.
example : w049882 := by
  intro hElimination hShift
  refine power_bound_for_closed_support
    (fun σ φ K _ _ _ _ w f τ U a γ g δ J hData hlt hcoeff => hElimination σ φ K w f τ U a γ g δ J
      ⟨⟨hData.shift.base, hData.shift.lead, hData.shift.total⟩, hData.fg, hData.weightBound, hData.lt,
        hData.box, hData.exists_nonzero_supported⟩ hlt hcoeff) ?_
  intro p _ K _ r n S hS
  obtain ⟨τ, hτ, hc⟩ := hShift p K r n S hS
  exact ⟨τ, ⟨hτ.base, hτ.lead, hτ.total⟩, hc⟩
example : w560482 = HomogeneousLiftFromLevelZero := rfl
example : w560482 := homogeneous_lift_from_level_zero
end
""",
    ])


def uniform_comparisons(directory):
    """Run after abc_certificate, reusing the integer height and Witt definitions."""
    # Turn the original pointwise theorem header into a proposition. Preserve
    # every binder, including the preliminary estimate at two arbitrary thresholds.
    header = original(directory, "P.M00169", (23, 27)).strip()
    if not header.startswith("theorem w126023 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 pointwise transfer header")
    pointwise = header.removeprefix("theorem w126023 ").removesuffix(" := by").replace(") :\n", "),\n")
    return "\n".join([
        "section",
        original(directory, "P.M35199", (5, 6), (15, 16), (26, 31), (46, 46)),
        original(directory, "P.M44363", (10, 10)),
        "open MvPolynomial",
        original(directory, "P.M44363", (22, 36), (38, 38)),
        original(directory, "P.M09223", (18, 19), (21, 22), (32, 32), (35, 43), (60, 60)),
        original(directory, "P.M44798", (5, 5), (8, 10), (24, 24)),
        "open w439130 w439130.E",
        "def originalPointwiseTransfer : Prop := ∀ " + pointwise,
        "section",
        original(directory, "P.M14996", (85, 92)).replace("theorem w900454", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_size_bounds hι hκ hφ hn hnk hs",
        "end",
        original(directory, "P.M44798", (89, 89)),
        """
open RationalAbcReading RationalAbcReading.UniformTransfer
open w403962.w089526
set_option smartUnfolding false

example : @w439130.E.w093809 = @CompatibleRepresentative := rfl
example : @w439130.E.w157367 = @PreliminarySelection := rfl
example : w443265 = ExtendedVariables := rfl
example : w866719 = ExtendedRelations := rfl
example : w871630 = extendedSize := rfl
example : w439130.w564828.w935577 = squareEnvelope := rfl
example : w439130.w564828.w877623 = UniformFiniteBound := rfl
example : originalPointwiseTransfer = PointwiseTransfer := rfl
example (h : originalPointwiseTransfer) : w439130.w564828.w192611 := uniform_transfer h

end
""",
    ])


def preliminary_comparisons(directory):
    """After uniform_comparisons. Reuse the reading types for nominal rule records."""
    # The two renamed fields directly reference the corresponding reading records.
    # Keep the original local and uniform quantifiers, thresholds and inequalities.
    rules = original(directory, "P.M67108", (63, 68), (77, 84), (88, 90), (93, 94))
    rules = rules.replace(".v783589", ".All").replace(".v855993", ".WellFormed")
    rules = rules.replace("(.t r.z {f.ϖ} r.θ)", "(.atPoint r.z {f.ϖ} r.θ)")
    header = original(directory, "P.M86123", (121, 131)).strip()
    if not header.startswith("theorem w461425 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 fixed-system reduction header")
    reduction = header.removeprefix("theorem w461425 ").removesuffix(" := by").replace(") :\n", "),\n")
    variables = original(directory, "P.M86123", (25, 25)).strip().removeprefix("variable ")
    return "\n".join([
        "section",
        "set_option smartUnfolding false",
        original(directory, "P.M35199", (5, 5), (9, 13), (46, 46)),
        original(directory, "P.M18430", (15, 15), (17, 18), (25, 32), (47, 47)),
        original(directory, "P.M87160", (6, 8), (17, 25)),
        original(directory, "P.M09895", (16, 23), (38, 43), (114, 114)),
        original(directory, "P.M09223", (18, 18), (20, 20), (32, 32)),
        original(directory, "P.M67108", (5, 5), (10, 12), (14, 14)),
        """
open RationalAbcReading RationalAbcReading.Preliminary
open w439130 w439130.E w439130.w873140 w403962.v823908
open RationalAbcReading.LocalEstimate renaming LatticeExpression → w689164, Constraint → w667447
open RationalAbcReading.Preliminary renaming
  RuleSystem → w673368,
  sourceTest → v466245, AdmissibleData → w077423, LengthBounds → w877795,
  ThresholdAtLeast → w714560, Parameters → v074912, LocalBounds → w949130,
  Choices → w095908, stageSystem → w462499, vertexThreshold → w940986
""",
        rules,
        "def originalLocalReduction : Prop := ∀ " + variables + " " +
        reduction.replace(".v855993", ".WellFormed").replace("v074912.sz", "Parameters.sz")
        .replace("w600693", "ChosenGridExtension"),
        original(directory, "P.M86123", (170, 171)).replace("theorem w250139", "example", 1),
        "  exact scaled_error_le_slack hk hs",
        original(directory, "P.M86123", (194, 196)).replace("theorem w266498", "example", 1),
        "  exact iteration_cost_le_amplification hk a s n",
        """
example : w846084.w158538 = GridExtension := rfl
example : w846084.w892680 = factorialGridBound := rfl
example : w600693 = GridExtension recursiveGridBound := rfl
example : w004386 = slack := rfl
example : w310640 = gridOrder := rfl
example : w204082 = countFactor := rfl
example : w673512 = inputScale := rfl
example : w564828.w783123 = amplificationFactor := rfl
example : w262951 = amplifiedGrowth := rfl
example : w903476 = RuleInequalities := rfl
example : w123803 = LocalSelection := rfl
example : w522312 = Separated := rfl
example : w731778 = UniformLocalSelection := rfl
example : originalLocalReduction = LocalReduction := rfl
example : w035431 = PreliminaryTransfer := rfl
example (hRec : w600693) (hReduce : originalLocalReduction) : w035431 :=
  uniform_preliminary_selection hRec hReduce
end
""",
    ])


def fixed_comparisons(directory):
    """After preliminary_comparisons, reuse the same nominal records and stage system."""
    # Replay the original predicates for the discretization and data transfer.
    # Alias only the existing records, stage system, and their projection names.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return text.replace("v074912.sz", "Parameters.sz").replace(".v855993", ".WellFormed")

    variables = excerpt("P.M86123", (25, 25)).strip().removeprefix("variable ")
    header = excerpt("P.M86123", (67, 87)).strip()
    if not header.startswith("theorem w941036 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 terminal vanishing header")
    terminal = header.removeprefix("theorem w941036 ").removesuffix(" := by").replace(") :\n", "),\n")
    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary
open w439130 w439130.E w439130.w949381
open RationalAbcReading.LocalEstimate renaming LatticeExpression → w689164, Constraint → w667447
open RationalAbcReading.Preliminary renaming
  Parameters → v074912, LocalBounds → w949130,
  AdmissibleData → w077423, LengthBounds → w877795, stageSystem → w462499
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (25, 25), (31, 36), (46, 46), (48, 48), (53, 59),
                (85, 103), (113, 114)),
        excerpt("P.M87160", (6, 6), (29, 30), (42, 45)),
        "end w403962.v823908",
        excerpt("P.M58491", (6, 6), (9, 38)),
        excerpt("P.M71072", (5, 5), (16, 20), (28, 29), (42, 44), (49, 49), (104, 106)),
        excerpt("P.M65210", (6, 6), (12, 12), (90, 124), (170, 194)),
        "open w403962 w403962.v823908 w403962.w895625 w403962.w980814",
        excerpt("P.M67705", (59, 61)),
        "def originalTerminalReduction : Prop := ∀ " + variables + " " +
        terminal.replace("w600693", "ChosenGridExtension"),
        excerpt("P.M56978", (48, 59)).replace("theorem w602794", "example", 1),
        "  exact expanded_representative",
        """
example : @w193424 = @expandedPoint := rfl
example : @w061883 = @expandedNumerator := rfl
example : @w479237 = @expandedExponent := rfl
example : @w797570 = @CongruentPoints := rfl
example : w300359 = EvaluationBound := rfl
example : w300359 := evaluation_bound
example : @w778776 = @Approximates := rfl
example : @w706972 = @FactorBounds := rfl
example : @w492506 = @Discretization := rfl
example : @w101307 = @StageSystemsWellFormed := rfl
example : @w414963 = @SlotWeightBound := rfl
example : @w528266 = @Admissibility := rfl
example : originalTerminalReduction = TerminalReduction := rfl
example (h : originalTerminalReduction) : originalLocalReduction := fixed_reduction h

variable [v074912]
example : w492506 := discretize
example : w101307 := stage_systems_well_formed
example : w414963 := slot_weight_le_one
example : w528266 := expanded_admissibility
""",
        "section",
        excerpt("P.M86123", (25, 25)).replace("[v074912] ", ""),
        excerpt("P.M86123", (53, 55)).replace("theorem w745599", "example", 1),
        "  exact stage_separated hk he w938749 x",
        "end",
        "end",
    ])


def terminal_comparisons(directory):
    """After fixed_comparisons, replay the stage and product statements."""
    # The common language for the two readings consists of the nominal records,
    # constraints, their interpretation and the stage system on those records.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return (text.replace("v074912.sz", "Parameters.sz").replace("w600693", "ChosenGridExtension")
                .replace("w689164", "LatticeExpression").replace("w667447", "Constraint")
                .replace(".t ", ".atPoint ").replace("w465421", "truncatedConstraints"))

    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w357961 w357961.w560388.w846893 w439130 w439130.E
open RationalAbcReading.Preliminary renaming
  Parameters → v074912, LocalBounds → w949130, LengthBounds → w877795,
  stageSystem → w462499, ruleTest → w988748
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (27, 29), (55, 56), (61, 67), (85, 87), (105, 114)),
        excerpt("P.M87160", (6, 6), (27, 28), (32, 40)),
        "end w403962.v823908",
        excerpt("P.M65210", (6, 6), (12, 12), (126, 149)),
        "end w403962.w895625",
        "open w403962 w403962.v823908 w403962.w895625",
        """
example : @w692926 = @activeSlots := rfl
example : w273444 = cumulativeWeight := rfl
example : w001238 = stageMultiplicity := rfl
example : @w809312 = @originalCoordinate := rfl
example : @w928214 = @embedPolynomial := rfl
example : @w658734 = @newStage := rfl
example : @w075097 = @ProductExtension := rfl
example (products : ∀ [v074912], w075097) : originalTerminalReduction :=
  terminal_reduction products
example (products : ∀ [v074912], w075097) : originalLocalReduction :=
  fixed_reduction (terminal_reduction products)
""",
        excerpt("P.M67705", (71, 76), (164, 179)).replace("theorem w073883", "example", 1),
        """  exact rule_length_lt_one span hL hk hn hρ hu hp hN hy he w938749 w396452
    w727006 w350140 w328243 hR i
end
""",
    ])


def product_weight_comparisons(directory):
    """After terminal_comparisons, check both weight inputs to P.M13230."""
    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary
open w357961 w357961.w560388.w846893
open RationalAbcReading.Preliminary renaming Parameters → v074912
attribute [local instance] slotDecidableEq
""",
        original(directory, "P.M71072", (5, 5), (16, 16), (28, 29), (42, 42),
                 (45, 48), (51, 51), (61, 63), (104, 106)),
        original(directory, "P.M65210", (6, 6), (12, 12), (151, 164)).replace(
            "v074912.sz", "Parameters.sz"),
        "end w403962.w895625",
        original(directory, "P.M87160", (6, 6), (128, 140)),
        """
open w403962.v823908 w403962.w895625
example : @w629505 = @slotWeight := rfl
example : @w479210 = @restrictedWeight := rfl
example : @w066917 = @ProductCutoff := rfl
example [v074912] : w066917 := product_cutoff
example : w042320 = ProductWeights := rfl
example : w042320 := product_weights
end
""",
    ])


def product_comparisons(directory):
    """Replay both grids and the six transfer statements after product_weight_comparisons."""
    # Use the shared lattice expressions throughout. The two original predicates
    # for each branch should differ only by their choice of grid test.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return (text.replace("w439130.w949381.w465421", "truncatedConstraints")
                .replace("w439130.w667447", "Constraint").replace("w667447", "Constraint")
                .replace("w689164", "LatticeExpression").replace(".v350108", ".joinList")
                .replace(".t ", ".atPoint ").replace("v074912.w623496", "Parameters.grid")
                .replace("v074912.w521024", "Parameters.grid_le"))

    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w357961 w357961.w560388.w846893 w439130
open RationalAbcReading.Preliminary renaming Parameters → v074912
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (55, 56), (61, 62), (69, 85), (114, 114)),
        excerpt("P.M87160", (6, 6), (11, 15), (47, 126), (140, 140)),
        excerpt("P.M71072", (5, 5), (16, 16), (22, 26), (28, 29), (42, 42),
                (51, 59), (104, 106)),
        excerpt("P.M65210", (6, 6), (12, 12), (24, 88), (166, 168)),
        "end w403962.w895625",
        """
open w403962 w403962.w895625
example : @v823908.w140159 = @fullGridTest := rfl
example : @w140159 = @gridTest := rfl
example : @v823908.w534803 = @baseTest := rfl
example : @v823908.w736890 = @MeetsTest := rfl
example : @v823908.w005523 = @copyPolynomial := rfl
example : @v823908.w212192 = @copyDifference := rfl
example : v823908.w966416 = RelationTransfer fullTests := rfl
example : v823908.w819789 = FactorTransfer fullTests := rfl
example : v823908.w794577 = CopyTransfer fullTests := rfl
example [v074912] : w966416 = RelationTransfer chosenTests := rfl
example [v074912] : w819789 = FactorTransfer chosenTests := rfl
example [v074912] : w794577 = CopyTransfer chosenTests := rfl
example [v074912] : w579666 = ProductReduction := rfl
example [v074912] : w579666 := product_reduction
example [v074912] (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    w075097 := product_extension r f c
example (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    originalTerminalReduction := terminal_of_transfers r f c
example (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    originalLocalReduction := fixed_reduction (terminal_of_transfers r f c)
end
""",
    ])


def full_transfer_comparisons():
    """Use the source declarations already replayed by product_comparisons."""
    return """
section
set_option smartUnfolding false
open RationalAbcReading.Preliminary w403962.v823908

example : w966416 := relation_transfer
example : w819789 := factor_transfer
example : w794577 := copy_transfer
example : originalTerminalReduction := terminal_vanishing
example : originalLocalReduction := local_reduction
example (hRec : w600693) : w035431 := preliminary_transfer_of_grid hRec
end
"""


def local_assembly_comparisons(directory):
    """Run after full_transfer_comparisons. Reuse its original grid and local predicates."""
    def scaling(*ranges):
        return (original(directory, "P.M56765", *ranges)
                .replace("w689164", "LatticeExpression").replace("w667447", "Constraint")
                .replace("w300223", "rescaleConstraint").replace("w673368", "RuleSystem")
                .replace("v922959", "Rule"))

    return "\n".join([
        """
namespace OriginalScaling
open RationalAbcReading RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w439130 w403962.v823908
open w439130.w873140 (w262951)
open w403962.w089526 (originalPointwiseTransfer)
set_option smartUnfolding false
""",
        # The repeated arithmetic definitions live in this private comparison namespace.
        original(directory, "P.M67108", (6, 9), (13, 13)),
        scaling((10, 17)),
        "end w731238",
        scaling((46, 46), (48, 48)),
        scaling((73, 77)).replace("theorem w106077", "example", 1),
        "  exact rescale_rule_inequalities he w681963 hF hη pos h",
        """
example : @w932840 = @rescaleRule := rfl
example : w405816 = rescaleSystem := rfl
example : w693083 = scaledGrowth := rfl
example : w761092 = heightEnvelope := rfl
example (D : LocalLengthModel) (hD : LocalLengthEstimate D) {L : ℕ → ℕ → ℕ} (hL : RawRuleEstimate D L) :
    w731778 (w693083 L) := uniform_local_selection D hD L hL
example (D : LocalLengthModel) (hD : LocalLengthEstimate D) {L : ℕ → ℕ → ℕ} (hL : RawRuleEstimate D L)
    (hRec : w600693) (hGrid : w846084.w158538 w846084.w892680) (bridge : originalPointwiseTransfer) :
    w564828.w877623 v285448 (w761092 L) :=
  uniform_prime_selection_of_rules D hD hL hRec hGrid bridge
end OriginalScaling
""",
    ])


def rule_sizes_comparisons(directory):
    """The original bounds use the same finite set and the same explicit growth function."""
    def header(module, start, stop, name):
        text = original(directory, module, (start, stop)).strip()
        if not text.startswith("theorem " + name + " ") or not text.endswith(" := by"):
            raise ValueError("Unexpected proof boundary for " + name)
        return text.replace("theorem " + name, "example", 1)

    return "\n".join([
        """
namespace OriginalSizes
open RationalAbcReading RationalAbcReading.Preliminary
set_option smartUnfolding false
""",
        original(directory, "P.M14276", (137, 142)),
        "example : w227886 = firstSize := rfl",
        "example : w799146 = requiredSizes := rfl",
        header("P.M58663", 54, 57, "w595403").replace("w799988", "ScaleBounds"),
        "  exact requiredSizes_bounds w619423 hQ hn ht",
        header("P.M77876", 35, 36, "w859533").replace("w403962.w847092", "orderCutoff"),
        "  exact log_le_scale hn hT w513829 h",
        """
example (D : LocalLengthModel) (C : ℕ → ℝ → ℝ → Finset ℝ → Prop)
    (build : SizeConstruction C) (select : SelectionFromSizes C D) :
    RawRuleEstimate D explicitGrowth := explicit_raw_rule_estimate C build select
end OriginalSizes
""",
    ])


def integration_proof(bridge):
    """Replay a bridge after supplying its original dependencies in the current environment."""
    text = (ROOT / f"Integration/{bridge}.lean").read_text(encoding="utf-8")
    return re.sub(r"^import [\w.]+\n", "", text, flags=re.M)


def local_estimate_comparisons(directory):
    """Keep both original records distinct and test the conversion at the assembly inputs."""
    # The four inequalities on s precede the prime-dependent conclusion.
    # Stop at this conjunction, keeping the order of the original quantifiers.
    prefix = original(directory, "P.M67108", (54, 56)).strip()
    if not prefix.startswith("def w779380 ") or not prefix.endswith("* s.N ∧"):
        raise ValueError("Expected the project 11 local parameter conditions")
    parameter_bounds = prefix.replace("def w779380 ", "def originalParameterBounds ", 1).removesuffix(" ∧")
    return "\n".join([
        original(directory, "P.M41727", (11, 11), (147, 156), (170, 172)),
        "section",
        "open MeasureTheory ProbabilityTheory",
        original(directory, "P.M31764", (11, 11), (17, 20), (22, 22), (25, 35),
                 (38, 40), (59, 59), (167, 167)),
        original(directory, "P.M29448", (12, 12), (15, 17), (84, 84)),
        original(directory, "P.M67108", (5, 8), (14, 14)),
        original(directory, "P.M31216", (13, 13)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        original(directory, "P.M31216", (125, 136), (154, 154)),
        original(directory, "P.M57609", (6, 6)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        "open w357961.w560388.w779380 (w733344 w957165)",
        original(directory, "P.M57609", (39, 50), (98, 101), (104, 104), (130, 130)),
        integration_proof("LocalParameters"),
        integration_proof("LocalGeometry"),
        """
section
open w439130.w873140 RationalAbcReading RationalAbcReading.LocalEstimate
open w357961.w560388 (w816080)
""",
        parameter_bounds,
        """
example : originalParameterBounds w885786 := by
  intro ι _ _ dep n c E hι hd hc hE
  obtain ⟨s, hA, hε, hN, hF, _⟩ := choose_local_parameters dep n c E hι hd hc hE
  exact ⟨⟨s.A, s.ε, s.A_pos, s.ε_pos⟩, hA, hε, hN, hF⟩

example : w879222 = logRadius := rfl
example : w885786 = auxiliaryHeight := rfl
example : @w132213 = @massLowerBound := rfl
example : w147890 = ExplicitHeightBounds := rfl
example : w147890 := Original.explicitHeightBounds
example : w344962 := Original.scaleInequalities
example : @w357961.w560388.w779380.w733344 = @gaussianPairs := rfl
example : @w357961.w560388.w779380.w957165 = @level := rfl
example : w735663 = SlabBound := rfl
example : w735663 := Original.slabMeasureBound
example : w693193 := Original.boxMeasureBounds
example : w756988 := Original.boxMeasureBounds Original.scaleInequalities
end
end
""",
    ])


def local_arithmetic_comparisons(directory):
    """Check the original lattice expressions on both sides of congruence transfer."""
    return "\n".join([
        original(directory, "P.M31764", (11, 11), (14, 14), (167, 167)),
        original(directory, "P.M41727", (11, 19), (26, 30), (104, 104), (172, 172)),
        original(directory, "P.M56484", (7, 9), (15, 17), (121, 121)),
        original(directory, "P.M35199", (3, 6)),
        "open w357961.w560388 (w689164)",
        original(directory, "P.M35199", (33, 46)),
        original(directory, "P.M38138", (8, 8)),
        "variable {ι : Type}",
        original(directory, "P.M38138", (48, 50)),
        "end w439130.G",
        original(directory, "P.M67108", (18, 18), (25, 26), (29, 31), (52, 52)),
        "end w439130.w873140",
        original(directory, "P.M31216", (13, 13), (15, 15)),
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        "variable {ι : Type} [Fintype ι] [DecidableEq ι]",
        original(directory, "P.M31216", (114, 122), (154, 154)),
        original(directory, "P.M57609", (6, 6), (8, 8)),
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        original(directory, "P.M57609", (91, 97), (130, 130)),
        # The representative of a point is compared modulo the kernel of π N.
        # Keep both duality records distinct and transfer all five fields.
        original(directory, "P.M62496", (7, 10), (14, 14), (18, 25), (34, 34), (44, 53)),
        "end w357961.w560388.w846893",
        original(directory, "P.M57609", (6, 6)),
        "open w357961",
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        original(directory, "P.M57609", (76, 81), (130, 130)),
        integration_proof("TranslatedSpan"),
        integration_proof("LocalArithmetic"),
    ])


def saturation_comparisons(directory):
    """Compare the original P.M19226 headers, without replaying theorem bodies."""
    module = "P.M19226"
    prefix = "RationalAbcReading.Elimination."
    def header(start, end, name, proof):
        text = original(directory, module, (start, end)).strip()
        begin = "theorem " + name + " "
        if not text.startswith(begin) or " := " not in text:
            raise ValueError("Unexpected P.M19226 header: " + name)
        return "example " + text[len(begin):].split(" := ", 1)[0] + " := " + prefix + proof

    # A separately declared structure would give a different type. Verify
    # the field declarations are textually identical after the sole rename.
    record = original(directory, module, (101, 104)).strip().replace(
        "structure w279396", "structure PolynomialDerivationPreservesDegree")
    reading = (ROOT / "RationalAbc/Elimination/SaturatedIterateDeterminant.lean").read_text(encoding="utf-8")
    if record not in reading:
        raise ValueError("P.M19226 operator record differs from the reading")
    return "\n".join([
        "namespace OriginalSaturatedIterates",
        "open Polynomial",
        original(directory, module, (9, 24)),
        "example : @v609327 = @" + prefix + "saturation := rfl",
        header(26, 26, "w654590", "le_saturation W"),
        header(28, 28, "w020735", "mem_saturation_of_smul ha h"),
        header(32, 33, "w149235", "exists_dependent_iterate v h"),
        header(53, 55, "w040407", "iterate_mem_saturation T hT hm k"),
        header(83, 84, "w569194", "card_le_of_mem_saturation hw h"),
        "end saturation",
        original(directory, module, (98, 99)),
        "abbrev w279396 (T : A[X] →+ A[X]) : Prop := " + prefix + "PolynomialDerivationPreservesDegree T",
        original(directory, module, (106, 106)),
        header(108, 108, "w279396.smul", "PolynomialDerivationPreservesDegree.smul h a"),
        header(112, 112, "w279396.v747483", "PolynomialDerivationPreservesDegree.natDegree_X_pow_le h k"),
        header(126, 126, "w279396.v951357", "PolynomialDerivationPreservesDegree.natDegree_le h f"),
        header(136, 136, "w279396.w872175", "PolynomialDerivationPreservesDegree.iterate_natDegree_le h f i"),
        header(141, 143, "w958239", "sum_smul_eq_coeff_matrix w573381 g"),
        header(150, 151, "w261480", "det_mem_iterate_span w573381"),
        original(directory, module, (163, 163)),
        header(165, 166, "w516070", "linearIndependent_derivative_iterates hf hp"),
        header(189, 190, "w279396.v548843", "PolynomialDerivationPreservesDegree.linearIndependent_iterates h hT hf hp"),
        header(199, 201, "w279396.v121621", "PolynomialDerivationPreservesDegree.det_ne_zero h hT hf hp"),
        "end polynomial",
        "end OriginalSaturatedIterates",
    ])


def comparisons(directory):
    # Recreate just the original definitions in their own namespaces. Omit the
    # imports and unused sections, leaving the mathematical statements unchanged.
    frame = original(directory, "Q.M32042", (7, 9), (32, 33), (48, 56), (83, 83), (114, 114))
    support = original(directory, "P.M53904", (8, 63), (72, 72))
    # This unused namespace opening would require importing number field theory.
    target = original(directory, "Statements.AbcInequalityRationals").removeprefix("import Mathlib\n").replace(
        "open NumberField Height IsDedekindDomain Real Module\n", "", 1
    )
    return "\n".join([original(directory, "P.M82031").removeprefix("import Mathlib\n"),
                      saturation_comparisons(directory),
                      coordinate_definitions(directory), frame, certificate_definitions(directory), support,
                      abc_certificate(directory), COMPARE_WEIGHTS, target, COMPARE_ABC,
                      elimination_comparisons(directory), uniform_comparisons(directory),
                      preliminary_comparisons(directory), fixed_comparisons(directory),
                      terminal_comparisons(directory), product_weight_comparisons(directory),
                      product_comparisons(directory), full_transfer_comparisons(),
                      local_assembly_comparisons(directory), rule_sizes_comparisons(directory),
                      local_estimate_comparisons(directory), local_arithmetic_comparisons(directory)])


# The imports and module headers are replaced by the reading edition's
# standalone imports. These modules are in dependency order.
WEIGHT_MODULES = (
    "P.M14500", "P.M82031", "P.M60500", "P.M96790", "P.M70114", "P.M76242", "P.M74503", "P.M35664",
    "P.M53904", "Q.M49862", "Q.M31110", "Q.M54411", "P.M09440", "P.M48633", "P.M03202", "P.M66244",
    "P.M26744", "P.M84377", "P.M68349", "P.M42692", "P.M21827", "P.M29515",
    "P.M55483", "P.M29792", "P.M58921",
    "P.M63695", "P.M94397", "P.M53227", "P.M03901",
    "P.M50915", "P.M84465", "P.M32309", "P.M13835", "P.M38660",
    "P.M48219", "P.M13441", "P.M30284",
    "P.M42316", "P.M65465", "P.M41035", "P.M77618", "P.M12917", "P.M10113", "P.M34862",
)

# Resolve private declarations in both versions. Compare all types with
# matching universe parameters. For definitions, also compare the terms.
CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let env ← getEnv
  let priv := env.constants.fold (init := ({} : NameMap Name)) (fun r n _ =>
    if let some n' := privateToUserName? n then r.insert n' n else r)
  -- The elaborator can stop at distinct recursive helpers even when their
  -- bodies reduce to the same term. Let the kernel decide such closed pairs.
  let same (a b : Expr) : MetaM Bool := do
    if ← isDefEq a b then return true
    return Lean.Kernel.isDefEqGuarded env {} a b
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a := (priv.find? a).getD a
    let b := (priv.find? b).getD b
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← same source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← same (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions and abbreviations"
"""


DECLARATION = re.compile(r"^(?:private )?(?:noncomputable )?(theorem|lemma|def|abbrev|structure) ([\w.']+)")
SCOPE = re.compile(r"(?:(?:noncomputable|@\[expose\] public) )?(namespace|section|end)(?: ([\w.']+))?")


def declarations(file, text):
    """Index the line-oriented declarations and scopes used in the source maps."""
    # These files have single-line comments and non-nested module doc comments.
    text = re.sub(r"--[^\n]*|/-.*?-/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    scopes, result = [], {}
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if scope := SCOPE.fullmatch(line):
            command, label = scope.groups()
            if command == "namespace" and not label:
                raise SystemExit(f"{file}:{number}: missing namespace name")
            if command == "end":
                if not scopes or (label and label != scopes[-1][1]):
                    raise SystemExit(f"{file}:{number}: unmatched {line}")
                scopes.pop()
            else:
                # Sections must be popped at 'end' but do not qualify names.
                scopes.append((command, label))
        elif head := DECLARATION.match(line):
            prefix = [name for command, name in scopes if command == "namespace"]
            result[str(number)] = (head[1], ".".join([*prefix, head[2]]))
    return result


def check_reference(index, file, line, kind, name):
    if not line or not re.fullmatch(r"[1-9][0-9]*", line):
        raise SystemExit(f"{file}: expected a positive declaration line for {name}, got {line!r}")
    actual = index.get(line)
    if actual is None:
        raise SystemExit(f"{file}:{line}: no declaration for {name}")
    if actual != (kind, name):
        raise SystemExit(f"{file}:{line}: expected {kind} {name}, found {actual[0]} {actual[1]}")


def declaration_pairs(source):
    """Check the file and line references before looking up fully qualified Lean names."""
    return checked_pairs(source, "weighted-count.tsv", WEIGHT_MODULES)


def checked_pairs(source, table, complete_modules=None):
    """Check both ends of each mapping. Only some maps cover entire source modules."""
    sources = {module: declarations(module, source(module)) for module in complete_modules or ()}
    drafts = {}
    pairs = []
    seen, readings = set(), set()
    with (ROOT / "data" / table).open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            module, line = row["source_module"], row["source_line"]
            if row["project"] != "project-11" or (complete_modules is not None and module not in sources):
                raise SystemExit(f"Unknown source in {table}: {module}")
            if module not in sources:
                sources[module] = declarations(module, source(module))
            if (module, line) in seen:
                raise SystemExit(f"Repeated source in {table}: {module}:{line}")
            a, b = row["source_name"], row["reading_name"]
            check_reference(sources[module], module, line, row["kind"], a)
            file = row["reading_file"]
            if file not in drafts:
                path = (ROOT / file).resolve()
                if path.suffix != ".lean" or not path.is_relative_to(ROOT):
                    raise SystemExit(f"Expected a project Lean file for {b}, got {file}")
                drafts[file] = declarations(file, path.read_text(encoding="utf-8"))
            check_reference(drafts[file], file, row["reading_line"], row["kind"], b)
            if b in readings:
                raise SystemExit(f"Repeated reading declaration in {table}: {b}")
            readings.add(b)
            seen.add((module, line))
            pairs.append(f"(`{a}, `{b})")
    if complete_modules is not None:
        expected = {(mod, i) for mod, index in sources.items() for i in index}
        if seen != expected:
            raise SystemExit(f"Missing or extra source rows in data/{table}")
    return pairs


def all_weights(directory):
    """Replay the archived modules with just the supporting definitions and lemmas they use."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    # A second structure declaration would create a distinct Lean type. Share
    # the translated one only after checking that its text differs by a rename.
    structure = excerpt("Q.M32042", (17, 20)).replace("w560912", "Filtration")
    if structure not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
        raise SystemExit("The filtration structure differs from Q.M32042")
    parts = [
        "import RationalAbc\nimport Lean\nnoncomputable section",
        coordinate_definitions(directory),
        local_estimate_comparisons(directory),
        excerpt("P.M01690", (8, 9), (13, 13), (33, 50), (277, 277)),
        excerpt("P.M28137", (8, 26), (34, 47), (51, 85), (88, 88),
                (90, 104), (109, 120), (436, 436)),
        excerpt("P.M90144", (8, 8), (76, 76), (113, 113)),
        excerpt("Q.M32042", (7, 9)),
        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
        excerpt("Q.M32042", (32, 39), (48, 56), (83, 83), (114, 114)),
        excerpt("Q.M18194", (7, 34), (230, 260), (275, 323), (325, 325)),
        excerpt("Q.M15210", (7, 11), (23, 28), (36, 54), (67, 75), (81, 86), (109, 121), (247, 247)),
    ]
    for module in WEIGHT_MODULES:
        parts.append(re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section)\n",
                            "", original(directory, module), flags=re.M))
        if module == "P.M35664":
            # Confine its `open Real` to the original file. The π notation
            # would otherwise mask the linear map named π in P.M62496.
            parts[-1] = "section\n" + parts[-1] + "\nend"
        if module == "P.M82031":
            parts.append(certificate_definitions(directory))
        if module == "P.M53904":
            parts.append(abc_certificate(directory))
        if module == "P.M26744":
            # Additional lemmas used in the passage from support to vanishing.
            parts.extend([
                excerpt("Q.M43683", (7, 27), (38, 38), (184, 184)),
                excerpt("Q.M97701", (7, 12), (24, 34), (38, 46), (61, 67)),
                excerpt("P.M44118", (8, 35), (41, 53), (63, 106), (108, 166),
                        (171, 197), (213, 226), (242, 270), (277, 292), (358, 358)),
                excerpt("P.M28137", (8, 11), (87, 88), (122, 125), (135, 201), (216, 235),
                        (244, 265), (274, 294), (329, 363), (434, 436)),
                excerpt("P.M01690", (8, 9), (13, 13), (33, 33), (94, 105), (277, 277)),
                excerpt("P.M81211", (7, 63), (90, 94), (99, 108), (118, 126), (137, 161), (174, 174)),
                excerpt("P.M04901", (6, 34), (87, 87), (188, 188)),
                excerpt("P.M67784", (6, 14), (22, 23), (42, 44), (133, 133)),
                excerpt("P.M34780", (8, 37), (106, 111), (126, 126)),
            ])
        if module == "P.M29515":
            parts.extend([
                local_arithmetic_comparisons(directory),
                excerpt("P.M87160", (6, 8), (11, 15)),
                "end w403962.v823908",
                excerpt("P.M81580", (10, 33)),
                "end w403962.v823908",
                excerpt("P.M08473", (8, 11), (34, 45), (69, 72), (132, 132)),
                excerpt("P.M58801", (9, 12), (34, 38), (56, 61), (156, 162)),
                # P.M41697 is present in full, so use the original export list.
                excerpt("P.M46214", (3, 9)),
            ])
    # These bridges need only the original declarations already replayed.
    # Run them at the original types without importing the full integration.
    for bridge in ("AuxiliaryPolynomial", "Construction", "PolynomialBounds", "PointWeights", "Contradiction",
                   "WeightTransfer", "SubstitutionWeights", "CoordinateSubstitution", "FactorMembership",
                   "FirstStage", "SecondStage"):
        parts.append(integration_proof(bridge))
    # Check the original order of the six arguments in P.M51623, line 29.
    parts.append("""
open RationalAbcReading.Original in
example : w439130.w564828.w747859 :=
  second_stage_membership weight_transfer
    (first_stage_membership weight_transfer (factor_membership coordinate_substitution substitution_weights))
""")
    pairs = declaration_pairs(lambda module: original(directory, module))
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    parser.add_argument("--all-weights", action="store_true",
                        help="also replay the indexed project 11 modules "
                             "and check the declaration map")
    args = parser.parse_args()
    if args.all_weights and not args.directory:
        parser.error("--all-weights requires the directory containing parts 10 and 11")
    code = "import RationalAbc\nimport Lean.Util.CollectAxioms\n" + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.all_weights:
        subprocess.run(["lake", "env", "lean", "--stdin"], input=all_weights(args.directory),
                       encoding="utf-8", cwd=ROOT, check=True)
    if args.directory:
        print("Matched project 11 weighted counts, polynomial support, auxiliary polynomial, "
              "local scale, height, Gaussian bounds, division, congruence and translated span, "
              "elimination inputs, certificates, preliminary and fixed-system reductions, "
              "product and terminal transfers, rule rescaling and size estimates, "
              "weighted point, both membership stages, radical bound and public abc conclusion.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
