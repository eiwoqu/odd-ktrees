import Original

open KTreeGraph

#check sharp_one
#check sharp_two
#check Sharp.exact_value
#check KTree.odd_of_room
#check KTree.odd_four
#check KTree.odd_with_witnesses
#check Chain.odd_from_bag
#check KTree.next_optimal_iff
#check KTree.from_steps

#print axioms sharp_one
#print axioms sharp_two
#print axioms Sharp.exact_value
#print axioms KTree.simple
#print axioms KTree.odd_three
#print axioms KTree.odd_four
#print axioms Two.transition
#print axioms Two.ready_step
#print axioms Two.ready
#print axioms Two.plain_odd
#print axioms KTree.odd_of_room
#print axioms KTree.canonical_exists
#print axioms KTree.canonical_renaming
#print axioms KTree.renaming_unique
#print axioms KTree.canonical_test
#print axioms KTree.optimal_iff
#print axioms KTree.failed_test_lower
#print axioms KTree.next_optimal_iff
#print axioms Sharp.tree
#print axioms Sharp.center_count
#print axioms Sharp.lower
#print axioms KTree.odd_universal
#print axioms Arm.reattach
#print axioms Arm.common_counts
#print axioms Chain.peel
#print axioms Chain.reduce
#print axioms Chain.odd_from_bag
#print axioms Separator.odd_iff
#print axioms Separator.proper_replace
#print axioms Separator.replacement_row
#print axioms Separator.blocked_clique
#print axioms Separator.eligible_clique
#print axioms Blockers.blocker_permutation
#print axioms FaceSplit.face_split
#print axioms _root_.LocalRepair.common_choice
#print axioms _root_.LocalRepair.clear_next
#print axioms KTreeGraph.LocalRepair.escape_local_swap
#print axioms KTreeGraph.LocalRepair.refill
#print axioms KTreeGraph.LocalRepair.repair_exposed
#print axioms Blockers.Bag.at_most_two
#print axioms Blockers.Bag.section_six
#print axioms Auxiliary.State.first_change
#print axioms Auxiliary.State.second_change
#print axioms Auxiliary.baseline_branch
#print axioms Auxiliary.parent_swap
#print axioms Auxiliary.two_directions
#print axioms Auxiliary.sole_direction_count
#print axioms Auxiliary.beyond_neighbour
#print axioms Auxiliary.restore_a
#print axioms Auxiliary.fallback
#print axioms Composition.siblings
#print axioms Composition.extend
#print axioms Composition.at_root
#print axioms KTree.private_root
#print axioms KTree.odd_with_witnesses
#print axioms KTree.from_steps
#print axioms Partial.retained
#print axioms Partial.preserve
#print axioms Partial.one_extra
#print axioms Incidence.exists_atlas
#print axioms Incidence.Atlas.vertex_walk
#print axioms Incidence.Atlas.connected
#print axioms Incidence.Atlas.incident_faces
#print axioms Incidence.Growth.euler
#print axioms Incidence.Atlas.bridge
#print axioms FullBag.zero_tip
#print axioms FullBag.trial_or_blocking
#print axioms FullBag.Success.usable
#print axioms FullBag.step_or_obstruction
#print axioms FullBag.universal_repair
#print axioms SeparatorSwap.cut_parent
#print axioms SeparatorSwap.temporary_proper
#print axioms SeparatorSwap.parent_count
#print axioms SeparatorSwap.parent_odd
#print axioms SeparatorSwap.restore_result
#print axioms SeparatorSwap.temporary_row
#print axioms SeparatorSwap.single_flip
#print axioms SeparatorSwap.exceptional_iff
#print axioms SeparatorSwap.ready_iff
#print axioms SeparatorSwap.ordered_iff
#print axioms Incidence.Atlas.grow
#print axioms Incidence.Growth.counts
#print axioms Incidence.Atlas.all_bags
#print axioms Incidence.Atlas.edge_in_bag
#print axioms Incidence.Atlas.separator
#check Incidence.Atlas.separator
#check FullBag.step_or_obstruction
#check SeparatorSwap.single_flip
#print axioms SeparatorSwap.restore_step
#check KTree.odd_k_plus_two
#check sharp_all
#print SharpBound
#check KTree.exact_test
#check KTree.dichotomy
#check IsKTree.odd_k_plus_two
#check IsKTree.exact_test
#check sharp_unordered
#print axioms KTree.no_isolated
#print axioms oddColorable_perm
#print axioms IsKTree.transfer
#print axioms KTree.birth_order
#print axioms Incidence.Atlas.goodLayout
#print axioms Incidence.Atlas.layout_zero_exit
#print axioms Incidence.Atlas.face_step
#print axioms FaceStep.step
#print axioms GoodBag.Scene.step
#print axioms GoodBag.Layout.classify
#print axioms KTree.change_one_at
#print axioms KTree.change_one
#print axioms Shadow.extend
#print axioms Pivot.repair
#print axioms GoodBag.Locked.Plan.move
#print axioms GoodBag.Locked.pivot
#print axioms GoodBag.Locked.close
#print axioms GoodBag.Layout.Obstacle.changeI
#print axioms GoodBag.Layout.Obstacle.changeII
#print axioms GoodBag.Layout.Obstacle.retry
#print axioms GoodBag.Layout.Obstacle.odd_aux
#print axioms GoodBag.Layout.Obstacle.resolve
#print axioms KTree.aligned
#print axioms Incidence.Atlas.reference
#print axioms GoodBag.Layout.Reference.trial
#print axioms GoodBag.Layout.Reference.baseline_good
#print axioms GoodBag.Layout.Reference.multi
#print axioms GoodBag.Layout.Reference.odd_or_step
#print axioms GoodBag.Layout.Reference.sole
#print axioms Incidence.Atlas.refine
#print axioms Incidence.Atlas.from_outward
#print axioms KTree.from_atlas_steps
#print axioms KTree.large
#print axioms KTree.odd_k_plus_two
#print axioms KTree.exact_test
#print axioms KTree.dichotomy
#print axioms sharp_all
#print axioms IsKTree.odd_k_plus_two
#print axioms IsKTree.exact_test
#print axioms sharp_unordered
#check IsKTree.oddValue_correct
#check IsKTree.solver_correct
#print axioms KTree.low_degree
#print axioms IsKTree.greedy_proper
#print axioms IsKTree.simple
#print axioms rowsPass_iff
#print axioms IsKTree.oddValue_correct
#print axioms Witness.check_iff
#print axioms findOdd_sound
#print axioms findOdd_complete
#print axioms findOdd_none_iff
#print axioms IsKTree.solver_correct
#check KashimaOzeki.sharp
#check KashimaOzeki.solve_correct
#print axioms KashimaOzeki.Addition.represent
#print axioms KashimaOzeki.readOrder
#print axioms KashimaOzeki.restrict_eq
#print axioms KashimaOzeki.tree_iff
#print axioms KashimaOzeki.valid_iff
#print axioms KashimaOzeki.admits_iff
#print axioms KashimaOzeki.solve_correct
#print axioms KashimaOzeki.sharp
