-- Adapted from K. Hübner's critical Casimir companion (2026), Apache-2.0.
import Lean
import Lean.Replay

/-! Kernel replay of safe project declarations against the external imports alone. -/
open Lean

def selected (m : Name) : Bool := (`CubicLimit).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CubicLimit}] {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if selected m then
      files := files + 1
      for i in data.imports do
        if !selected i.module && !base.any (fun j => j.module == i.module) then
          base := base.push {module := i.module}
      for info in data.constants do
        if info matches .axiomInfo _ then
          throw (IO.userError s!"unexpected axiom {info.name}")
        if !info.isUnsafe && !info.isPartial then
          decls := decls.insert info.name info
  let before ← importModules base {}
  if before.header.moduleNames.any selected then
    throw (IO.userError "the base contains project modules")
  let targets := #[`CubicLimit.strict_prefix_bounds,
    `CubicLimit.strict_limit_sandwich,
    `CubicLimit.strict_attain_from,
    `CubicLimit.strict_attain,
    `CubicLimit.attain_with_prefix,
    `CubicLimit.interior_prefix_image,
    `CubicLimit.child_margin,
    `CubicLimit.overlap_bound,
    `CubicLimit.start_six,
    `CubicLimit.overlap_six,
    `CubicLimit.walkRho_bounds,
    `CubicLimit.walkGreen_bounds,
    `CubicLimit.tilt_length_bound,
    `CubicLimit.prefactorFive_bounds,
    `CubicLimit.weighted_returns,
    `CubicLimit.estimate_eight_upper,
    `CubicLimit.walkConvolution_nonneg,
    `CubicLimit.walkConvolution_sum,
    `CubicLimit.fourWalks_series,
    `CubicLimit.coupling_bound,
    `CubicLimit.estimate_eight_from_walk_counts,
    `CubicLimit.cycle_overlap_bound,
    `CubicLimit.start_four,
    `CubicLimit.overlap_four,
    `CubicLimit.start_five,
    `CubicLimit.overlap_five,
    `CubicLimit.Farey.midpoint_approx,
    `CubicLimit.Farey.separation,
    `CubicLimit.Farey.midpoint_obstruction,
    `CubicLimit.Farey.two_extremes,
    `CubicLimit.Farey.right_gap,
    `CubicLimit.Farey.fail_moderate,
    `CubicLimit.Farey.unique_across,
    `CubicLimit.Farey.frequent_moderate,
    `CubicLimit.Farey.unsigned_obstruction,
    `CubicLimit.Farey.infinitely_many_approximants,
    `CubicLimit.Farey.irrational_of_extremes,
    `CubicLimit.Farey.rational_of_persistent_extremes
,
    `CubicLimit.Geometry.pair_integral,
    `CubicLimit.Geometry.integrated_path,
    `CubicLimit.Geometry.select_coupling,
    `CubicLimit.Geometry.incidence,
    `CubicLimit.Geometry.shell_l2,
    `CubicLimit.Geometry.shell_cost,
    `CubicLimit.Geometry.near_shell,
    `CubicLimit.Geometry.far_shell,
    `CubicLimit.Geometry.square_scale,
    `CubicLimit.Geometry.cold_scale,
    `CubicLimit.Geometry.cold_target,
    `CubicLimit.Geometry.one_detour,
    `CubicLimit.Geometry.undo_pair,
    `CubicLimit.Geometry.target_count,
    `CubicLimit.Geometry.cold_sum,
    `CubicLimit.Geometry.geometric,
    `CubicLimit.Geometry.geometric_down,
    `CubicLimit.Geometry.dyadic_gap,
    `CubicLimit.Geometry.dyadic_root,
    `CubicLimit.Geometry.near_total,
    `CubicLimit.Geometry.far_total,
    `CubicLimit.Geometry.leg_cost,
    `CubicLimit.Geometry.common_endpoint,
    `CubicLimit.Geometry.pressure_budget,
    `CubicLimit.Geometry.near_budget,
    `CubicLimit.Geometry.periodic_budget,
    `CubicLimit.Geometry.rounded_step,
    `CubicLimit.Geometry.integer_width,
    `CubicLimit.Geometry.floor_fiber,
    `CubicLimit.Geometry.cell_count,
    `CubicLimit.Geometry.incidence_product,
    `CubicLimit.Geometry.rounded_incidence,
    `CubicLimit.Geometry.box_cells,
    `CubicLimit.Geometry.expected_sum,
    `CubicLimit.Geometry.total_incidence,
    `CubicLimit.Geometry.local_radius,
    `CubicLimit.Geometry.budget_leg,
    `CubicLimit.Geometry.uniform_leg,
    `CubicLimit.Geometry.cold_comparison,
    `CubicLimit.Geometry.eventual_crossing,
    `CubicLimit.radial_gap,
    `CubicLimit.walkRho_equation,
    `CubicLimit.walkGreen_equations,
    `CubicLimit.walkGreen_bounded,
    `CubicLimit.green_of_radial,
    `CubicLimit.Hot.row_add,
    `CubicLimit.Hot.row_formula,
    `CubicLimit.Hot.row_lower,
    `CubicLimit.Hot.blocks,
    `CubicLimit.Hot.sampled,
    `CubicLimit.Hot.profile,
    `CubicLimit.Hot.grid,
    `CubicLimit.Hot.hot_bound,
    `CubicLimit.Hot.subcritical_scale,
    `CubicLimit.Hot.ordered_shift,
    `CubicLimit.lamp_overlap,
    `CubicLimit.Limit.grid_point,
    `CubicLimit.Limit.width,
    `CubicLimit.Limit.extract,
    `CubicLimit.Limit.rational_dense,
    `CubicLimit.Limit.planar_pair,
    `CubicLimit.Limit.planar_scale,
    `CubicLimit.Limit.planar_sum,
    `CubicLimit.Magnetic.direction,
    `CubicLimit.Magnetic.signs,
    `CubicLimit.Magnetic.expand,
    `CubicLimit.Magnetic.reach,
    `CubicLimit.Path.interpolate,
    `CubicLimit.Path.sum_squares,
    `CubicLimit.Path.one_bond,
    `CubicLimit.Path.gram_distance,
    `CubicLimit.Path.path_loss,
    `CubicLimit.Path.path_bound,
    `CubicLimit.Path.half_retention,
    `CubicLimit.Path.hessian_of_DSS,
    `CubicLimit.Path.path_limit,
    `CubicLimit.Path.hessian_of_moments,
    `CubicLimit.batch,
    `CubicLimit.overlap_of_batch,
    `CubicLimit.prefix_bounds,
    `CubicLimit.certified_step,
    `CubicLimit.limit_sandwich,
    `CubicLimit.attain,
    `CubicLimit.interval_image,
    `CubicLimit.StopTree.endpoint,
    `CubicLimit.StopTree.responses,
    `CubicLimit.StopTree.propagate,
    `CubicLimit.StopTree.root,
    `CubicLimit.stop_remainder,
    `CubicLimit.stem_series,
    `CubicLimit.stop_term,
    `CubicLimit.StopTree.counted,
    `CubicLimit.stop_bound,
    `CubicLimit.fieldMessage_deriv,
    `CubicLimit.fieldSlope_deriv,
    `CubicLimit.fieldSlope_bound,
    `CubicLimit.fieldMessage_lipschitz,
    `CubicLimit.fieldSlope_lipschitz,
    `CubicLimit.fieldMessage_eq_ratio,
    `CubicLimit.fieldMessage_bound,
    `CubicLimit.fieldNode_deriv,
    `CubicLimit.StopTree.ising,
    `CubicLimit.Threshold.attachment,
    `CubicLimit.Threshold.segment_bounds,
    `CubicLimit.Threshold.product_law,
    `CubicLimit.Threshold.free_response,
    `CubicLimit.Threshold.window,
    `CubicLimit.Threshold.block_bounds,
    `CubicLimit.Threshold.first_level,
    `CubicLimit.Threshold.lamp_target,
    `CubicLimit.Threshold.full_interval]
  for target in targets do
    unless decls.contains target do
      throw (IO.userError s!"missing target {target}")
  let after ← before.replay decls
  for (name,_) in decls do
    unless after.contains name do
      throw (IO.userError s!"missing declaration {name}")
  IO.println s!"Kernel replay passed for {files} modules and {decls.size} safe declarations."
  for target in targets do
    IO.println s!"Checked target {target}"
