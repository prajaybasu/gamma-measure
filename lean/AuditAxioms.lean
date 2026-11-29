module

import all GammaMeasure
import all GammaUniformDisk
import all GammaChartSeparation
import all GammaDiskShape
import all GammaUniformDeduction
import all GammaExponent
import all GammaSigmaOrbit
import all GammaDiazRoots
import all GammaDiazVandermonde
import all GammaIrrationalityExponent
import all GammaUniformTransport
import all GammaUniformBudget
import all GammaUniformSlacks
import all GammaScalarArithmetic
import all GammaUniformGeometry
import all GammaUniformArea
import all GammaUniformChord
import all GammaUniformTiles
import all GammaUniformTails
import all GammaUniformLaw
import all GammaNodeError
import all GammaLatticePacking
import all GammaNeighborSums
import all GammaTailIntegral
import all GammaDiskOrder
import all GammaDiskDifferences
import all GammaEntryBudgets
import all GammaCellSeparation
import all GammaReplayGeometry
import all GammaReleaseEndpoint
import all GammaChartScalars
import all GammaPhysicalDeterminant
import all GammaChartMatrix
import all GammaAnalyticVector
import all GammaRawExtrapolation
import all GammaDiskNodes
import all GammaPivotJets
import all GammaOuterGrowth
import all GammaRowMargins
import all GammaRootHeight
import all GammaBasisLattice
import all GammaFiniteHeight
import all GammaRootLattice
import all GammaRowDimensions
import all GammaDiskCells
import all GammaDegreeCoverage
import all GammaChartHeight
import all GammaThetaGrowth
import all GammaAnalyticIdentification
import all GammaRawRank
import all GammaFullContact
import all GammaChartContact
import all GammaFormalContact
import all GammaConversionEndpoint
import all GammaCoordinateResultant
import all GammaAnalyticTaylor
import all GammaShiftedSigma
import all GammaAnalyticRows
import all GammaCMPeriods
import all GammaHexIntegral
import all GammaHexLattice
import all GammaHexPeriod
import all GammaTorsionValues
import all GammaSigmaDuplication
import all LSG.Weierstrass.ZetaDef
import all GammaInvariantFactor
import all GammaPrimitive
import all GammaExtendDeriv
import all GammaFractionLeaf
import all GammaPeriodicField
import all GammaLeafResultant
import all GammaPeriodOrbit
import all LSG.Weierstrass.Legendre
import all GammaCommunityInputs
import all GammaLocalContact
import all GammaEllipticContact
import all GammaPlaceHeight
import all GammaDiskInterpolation
import all GammaTorsionJets
import all GammaSquareJets
import all GammaHexGerm
import all GammaHexHeight
import all GammaHexJets
import all GammaExtrapolation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms GammaMeasure.hex_kernel_trivial
#print axioms GammaMeasure.square_kernel_trivial
#print axioms GammaMeasure.CM.square_invariants
#print axioms GammaMeasure.CM.square_torsion
#print axioms GammaMeasure.CM.hex_invariants
#print axioms GammaMeasure.CM.hex_torsion
#print axioms GammaMeasure.CM.eta_lem
#print axioms GammaMeasure.CM.eta_rho
#print axioms GammaMeasure.entireMonomial_eq
#print axioms GammaMeasure.differentiable_entireMonomial
#print axioms GammaMeasure.CM.square_row_value
#print axioms GammaMeasure.CM.hex_row_value
#print axioms GammaMeasure.CM.square_sigma_gt_one
#print axioms GammaMeasure.CM.hex_sigma_gt_one
#print axioms GammaMeasure.CM.square_sigma_rows
#print axioms GammaMeasure.CM.hex_sigma_rows
#print axioms GammaMeasure.actual_hex_displacement
#print axioms GammaMeasure.actual_square_displacement
#print axioms GammaMeasure.EllipticModel.leaf_pole
#print axioms GammaMeasure.EllipticModel.primitive_fibre_ne
#print axioms GammaMeasure.EllipticModel.contact_at_chart
#print axioms GammaMeasure.EllipticModel.hex_factor_orders
#print axioms GammaMeasure.EllipticModel.square_factor_orders
#print axioms GammaMeasure.quarter_exponent_of_separation
#print axioms GammaMeasure.third_exponent_of_separation
#print axioms GammaMeasure.quarter_effective_of_separation
#print axioms GammaMeasure.third_effective_of_separation
#print axioms GammaMeasure.EllipticModel.coordinate_resultant_ne
#print axioms GammaMeasure.sigma_double

#print axioms GammaMeasure.consecutive_nonneg
#print axioms GammaMeasure.square_shift
#print axioms GammaMeasure.hex_shift
#print axioms GammaMeasure.factor_budget
#print axioms GammaMeasure.quarter_conversion
#print axioms GammaMeasure.third_conversion
#print axioms GammaMeasure.integration_denominator
#print axioms GammaMeasure.blaschke_log_lower
#print axioms GammaMeasure.disk_product
#print axioms GammaMeasure.determinant_comparison
#print axioms GammaMeasure.disk_second_moment
#print axioms GammaMeasure.summed_diaz
#print axioms GammaMeasure.conversion_contradiction
#print axioms GammaMeasure.jet_vandermonde
#print axioms GammaMeasure.horizontal_contact
#print axioms GammaMeasure.many_rows_full_rank
#print axioms GammaMeasure.column_denominator
#print axioms GammaMeasure.separation_cost
#print axioms GammaMeasure.height_to_denominator
#print axioms GammaMeasure.diaz_log_weight
#print axioms GammaMeasure.three_term_exclusion
#print axioms GammaMeasure.interval_pigeonhole
#print axioms GammaMeasure.dirichlet_box
#print axioms GammaMeasure.separated_factors_impossible
#print axioms GammaMeasure.auxiliary_polynomial
#print axioms GammaMeasure.projected_determinant
#print axioms GammaMeasure.quarter_minimum
#print axioms GammaMeasure.third_minimum
#print axioms GammaMeasure.eventual_exponent
#print axioms GammaMeasure.finite_height_polynomial
#print axioms GammaMeasure.chart_power
#print axioms GammaMeasure.conversion_charts
#print axioms GammaMeasure.integer_factor_separation
#print axioms GammaMeasure.small_irreducible
#print axioms GammaMeasure.conversion_root
#print axioms GammaMeasure.chart_separation
#print axioms GammaMeasure.separation_to_approximation
#print axioms GammaMeasure.row_exclusion
#print axioms GammaMeasure.distinguished_place_lower
#print axioms GammaMeasure.hadamard_det_norm_le
#print axioms GammaMeasure.infinitePlace_det_le
#print axioms GammaMeasure.finitePlace_det_le
#print axioms GammaMeasure.finprod_finitePlace_det_le
#print axioms GammaMeasure.other_places_det_le
#print axioms GammaMeasure.det_distinguished_place_lower_rel
#print axioms GammaMeasure.det_distinguished_place_lower
#print axioms GammaMeasure.lemma4_det_lower
#print axioms GammaMeasure.projected_column_from_disk
#print axioms GammaMeasure.normalized_jet_at_node
#print axioms GammaMeasure.projected_jet_error
#print axioms GammaMeasure.normalized_jet_map
#print axioms GammaMeasure.projected_column_of_disk_jets
#print axioms GammaMeasure.ordered_jet_basis
#print axioms GammaMeasure.ordered_jet_pivots
#print axioms GammaMeasure.determinant_of_disk_jets
#print axioms GammaMeasure.extrapolation_of_projected_lengths

#print axioms GammaMeasure.log_diskG0
#print axioms GammaMeasure.diskMu1_nonneg
#print axioms GammaMeasure.diskMu2_nonneg
#print axioms GammaMeasure.diskV_pos
#print axioms GammaMeasure.disk_sum_sq_le_card_mul_V
#print axioms GammaMeasure.neg_log_one_sub_le
#print axioms GammaMeasure.blaschkeDenom_ne_zero
#print axioms GammaMeasure.norm_blaschkeFactor_eq_one
#print axioms GammaMeasure.norm_blaschkeProd_eq_one
#print axioms GammaMeasure.norm_blaschkeProd_le_exp_neg_gain
#print axioms GammaMeasure.lagrangePoly_differentiable
#print axioms GammaMeasure.hermiteCardinal_differentiable
#print axioms GammaMeasure.hermiteInterpolant_differentiable
#print axioms GammaMeasure.norm_lagrangePoly_le
#print axioms GammaMeasure.lagrangePoly_shift_ne_zero
#print axioms GammaMeasure.lagrangeInvPow_differentiableOn
#print axioms GammaMeasure.norm_lagrangeInvPow_le
#print axioms GammaMeasure.norm_cardinalCoeff_le
#print axioms GammaMeasure.norm_hermiteInterpolant_le
#print axioms GammaMeasure.iteratedDeriv_pow_sub_at_self
#print axioms GammaMeasure.iteratedDeriv_pow_sub_mul_eq_zero
#print axioms GammaMeasure.iteratedDeriv_pow_sub_mul_self
#print axioms GammaMeasure.iteratedDeriv_hermiteCardinal_ne
#print axioms GammaMeasure.iteratedDeriv_hermiteCardinal_self
#print axioms GammaMeasure.iteratedDeriv_sub_hermiteInterpolant_eq_zero
#print axioms GammaMeasure.diffContOnCl_dslope_ball
#print axioms GammaMeasure.factor_out_single_node
#print axioms GammaMeasure.iteratedDeriv_eq_zero_of_mul_pow_ne
#print axioms GammaMeasure.factor_out_nodes
#print axioms GammaMeasure.disk_interpolation_bound
#print axioms GammaMeasure.disk_interpolation_of_sorted_dists

#print axioms GammaMeasure.hex_kernel_recurrence
#print axioms GammaMeasure.hex_kernel_le
#print axioms GammaMeasure.hex_primitive_ode
#print axioms GammaMeasure.hex_raw_map
#print axioms GammaMeasure.jet_mul_bound
#print axioms GammaMeasure.hex_vertical_mass
#print axioms GammaMeasure.hex_raw_arch
#print axioms GammaMeasure.hex_raw_error
#print axioms GammaMeasure.hex_leibniz_error
#print axioms GammaMeasure.jetDen_succ
#print axioms GammaMeasure.jetDen_dvd
#print axioms GammaMeasure.jetDen_pos
#print axioms GammaMeasure.hex_vertical_finite
#print axioms GammaMeasure.hex_raw_finite
#print axioms GammaMeasure.height_of_local_budgets
#print axioms GammaMeasure.jetDen_log
#print axioms GammaMeasure.hex_column_height

#print axioms GammaMeasure.hex_kernel_ode
#print axioms GammaMeasure.series_eq_of_derivative
#print axioms GammaMeasure.hex_kernel_square
#print axioms GammaMeasure.hex_kernel_unique
#print axioms GammaMeasure.hex_vertical_identification
#print axioms GammaMeasure.hex_row_budget
#print axioms GammaMeasure.hex_distinct_rows
#print axioms GammaMeasure.hex_parameter_coeff
#print axioms GammaMeasure.hex_parameter_mass
#print axioms GammaMeasure.hex_sigma_coeff
#print axioms GammaMeasure.scaled_jet_subst
#print axioms GammaMeasure.scaled_jet_diagonal
#print axioms GammaMeasure.scaled_jet_kernel
#print axioms GammaMeasure.hex_composed_error
#print axioms GammaMeasure.hex_sigma_taylor

#print axioms GammaMeasure.finite_nat
#print axioms GammaMeasure.finite_integer
#print axioms GammaMeasure.jetDen_power
#print axioms GammaMeasure.scaled_power_coeff
#print axioms GammaMeasure.jetMass_nonneg
#print axioms GammaMeasure.jetMass_mul
#print axioms GammaMeasure.jetMass_add
#print axioms GammaMeasure.jetMass_C_mul
#print axioms GammaMeasure.jetMass_C
#print axioms GammaMeasure.jetMass_X_mul
#print axioms GammaMeasure.jetMass_X_sq
#print axioms GammaMeasure.jetMass_mul_prev
#print axioms GammaMeasure.square_branch_mass
#print axioms GammaMeasure.squareCubic_linear
#print axioms GammaMeasure.square_branch_origin
#print axioms GammaMeasure.square_branch_cubic
#print axioms GammaMeasure.square_rate_inverse
#print axioms GammaMeasure.square_primitive_ode
#print axioms GammaMeasure.square_horizontal_rate
#print axioms GammaMeasure.jetMass_neg
#print axioms GammaMeasure.jetMass_primitive
#print axioms GammaMeasure.square_vertical_mass
#print axioms GammaMeasure.jetMass_pow
#print axioms GammaMeasure.jetMass_coeff
#print axioms GammaMeasure.square_raw_arch
#print axioms GammaMeasure.square_raw_map
#print axioms GammaMeasure.square_raw_finite
#print axioms GammaMeasure.square_column_height
#print axioms GammaMeasure.square_vertical_error
#print axioms GammaMeasure.jetMass_pow_sub
#print axioms GammaMeasure.square_raw_error
#print axioms GammaMeasure.square_parameter_mass
#print axioms GammaMeasure.square_composed_error
#print axioms GammaMeasure.square_branch_unique
#print axioms GammaMeasure.square_vertical_identification
#print axioms GammaMeasure.square_distinct_rows

#print axioms GammaMeasure.translated_jet_rank
#print axioms GammaMeasure.sigma_monomial_bound
#print axioms GammaMeasure.sigma_outer_bound

#print axioms GammaMeasure.pole_zero
#print axioms GammaMeasure.pole_one
#print axioms GammaMeasure.pole_add
#print axioms GammaMeasure.pole_mul
#print axioms GammaMeasure.pole_neg
#print axioms GammaMeasure.pole_det
#print axioms GammaMeasure.elliptic_resultant_pole
#print axioms GammaMeasure.elliptic_order_le_norm
#print axioms GammaMeasure.elliptic_parallel_budget
#print axioms GammaMeasure.elliptic_factor_contact

#print axioms GammaMeasure.derivative_contact
#print axioms GammaMeasure.intersection_contact
#print axioms GammaMeasure.shift_orbit_root_obstruction
#print axioms GammaMeasure.contact_budget_of_intersections
#print axioms GammaMeasure.det_row_orders
#print axioms GammaMeasure.evaluated_columns_contact
#print axioms GammaMeasure.sylvester_coeff_columns
#print axioms GammaMeasure.resultant_parallel_contact
#print axioms GammaMeasure.pad_contact_nodes
#print axioms GammaMeasure.resultant_germ_orders

#print axioms GammaMeasure.legendre_determinant_ne
#print axioms GammaMeasure.zeta_leaf_polynomial
#print axioms GammaMeasure.zeta_leaf_derivative
#print axioms GammaMeasure.chart_lcm_of_psi
#print axioms GammaMeasure.period_increment_ne
#print axioms GammaMeasure.period_orbit_polynomial

#print axioms GammaMeasure.primitive_of_invariant
#print axioms GammaMeasure.coprime_leafDeriv
#print axioms GammaMeasure.leaf_resultant_ne
#print axioms GammaMeasure.no_periodic_quotient_primitive
#print axioms GammaMeasure.fractionDifferential_compatible
#print axioms GammaMeasure.elliptic_fraction_no_primitive
#print axioms GammaMeasure.Periodic.hasDerivAt_ev
#print axioms GammaMeasure.Periodic.slope_no_primitive
#print axioms GammaMeasure.Periodic.elliptic_leaf_resultant

#print axioms GammaMeasure.hex_actual_vertical
#print axioms GammaMeasure.square_actual_vertical
#print axioms GammaMeasure.entire_monomial_jet
#print axioms GammaMeasure.sigma_growth_from_theta
#print axioms GammaMeasure.separation_from_period_pair
#print axioms GammaMeasure.quarter_exponent_from_disk_rows
#print axioms GammaMeasure.third_exponent_from_disk_rows
#print axioms GammaMeasure.row_rounding
#print axioms GammaMeasure.hex_raw_rank
#print axioms GammaMeasure.square_raw_rank
#print axioms GammaMeasure.quarter_effective_of_separation
#print axioms GammaMeasure.third_effective_of_separation

/-! Check transitive axiom dependencies for public and private project declarations. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  for root in #[`GammaMeasure, `GammaPlaceHeight, `GammaDiskInterpolation,
      `GammaExtrapolation, `GammaHexJets, `GammaHexHeight, `GammaHexGerm, `GammaSquareJets,
      `GammaTorsionJets, `GammaEllipticContact, `GammaLocalContact,
      `GammaCommunityInputs, `GammaPeriodOrbit,
      `GammaInvariantFactor, `GammaPrimitive, `GammaExtendDeriv, `GammaFractionLeaf,
      `GammaPeriodicField, `GammaLeafResultant, `LSG.Weierstrass, `LSG.LemniscateIndep,
      `GammaAnalyticRows, `GammaCMPeriods, `GammaHexIntegral, `GammaHexLattice, `GammaHexPeriod,
          `GammaTorsionValues, `GammaSigmaDuplication,
      `GammaAnalyticTaylor, `GammaShiftedSigma, `GammaCoordinateResultant, `GammaConversionEndpoint,
      `GammaFormalContact, `GammaChartContact, `GammaFullContact, `GammaRawRank,
          `GammaAnalyticIdentification, `GammaThetaGrowth, `GammaChartHeight,
          `GammaDegreeCoverage, `GammaRowDimensions, `GammaNodeError, `GammaRootLattice,
          `GammaFiniteHeight, `GammaBasisLattice, `GammaRootHeight, `GammaOuterGrowth,
          `GammaRowMargins, `GammaPivotJets, `GammaDiskNodes, `GammaRawExtrapolation,
          `GammaAnalyticVector, `GammaChartMatrix, `GammaLatticePacking, `GammaDiskDifferences,
          `GammaDiskOrder, `GammaTailIntegral, `GammaNeighborSums, `GammaDiskCells,
          `GammaPhysicalDeterminant, `GammaEntryBudgets, `GammaCellSeparation,
          `GammaReplayGeometry, `GammaChartScalars, `GammaReleaseEndpoint,
          `GammaUniformDisk, `GammaUniformLaw, `GammaUniformTails, `GammaUniformTiles,
          `GammaUniformChord, `GammaUniformArea, `GammaUniformGeometry,
          `GammaDiskShape, `GammaChartSeparation, `GammaScalarArithmetic,
          `GammaUniformSlacks, `GammaUniformBudget,
          `GammaUniformTransport, `GammaUniformDeduction,
          `GammaExponentStatement, `GammaExponent, `GammaUniformPrime,
          `GammaSigmaOrbit, `GammaDiazRoots,
          `GammaDiazVandermonde, `GammaIrrationalityExponent, `RS12] do
    let mut count : Nat := 0
    for (name, _) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      let modName := env.header.moduleNames[idx]!
      unless root.isPrefixOf modName do continue
      for ax in ← Lean.collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {modName} depends on unexpected axiom {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found for {root}"
    logInfo m!"Audited {count} declarations in {root}."
    total := total + count
  logInfo m!"Audited {total} project declarations."

#print axioms GammaMeasure.finiteHeight_eq_relIndex

#print axioms GammaMeasure.root_height_comparison

#print axioms GammaMeasure.quarter_release_exponent
#print axioms GammaMeasure.third_release_exponent
#print axioms GammaMeasure.quarter_release_effective
#print axioms GammaMeasure.third_release_effective

#print axioms GammaMeasure.UniformLaw.clipped_node_energy_upper
#print axioms GammaMeasure.UniformLaw.scaled_geometry
#print axioms GammaMeasure.UniformLaw.physical_moments
#print axioms GammaMeasure.UniformLaw.quarter_exponent
#print axioms GammaMeasure.UniformLaw.third_exponent

#print axioms GammaMeasure.UniformLaw.square_scalar_contraction
#print axioms GammaMeasure.UniformLaw.square_scalar_separation
#print axioms GammaMeasure.UniformLaw.hex_scalar_contraction
#print axioms GammaMeasure.UniformLaw.hex_scalar_separation
#print axioms GammaMeasure.UniformLaw.uniform_budgets
#print axioms GammaMeasure.UniformLaw.quarter_effective_analytic
#print axioms GammaMeasure.UniformLaw.third_effective_analytic
#print axioms GammaMeasure.UniformLaw.quarter_exponent_analytic
#print axioms GammaMeasure.UniformLaw.third_exponent_analytic

#print axioms GammaMeasure.irrationalityExponent_eq_iSup_liouvilleWith
#print axioms GammaMeasure.UniformLaw.quarter_not_liouvilleWith
#print axioms GammaMeasure.UniformLaw.third_not_liouvilleWith

#print axioms GammaMeasure.chart_sigma_global
#print axioms GammaMeasure.diazAt_all
#print axioms GammaMeasure.UniformLaw.quarter_irrationalityExponent_le
#print axioms GammaMeasure.UniformLaw.third_irrationalityExponent_le

#print axioms GammaExponent.main
