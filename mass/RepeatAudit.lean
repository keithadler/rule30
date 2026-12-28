import MovingProbe
import PairCount
import PairFloor
import PairCut
import EndpointTest
import Sharp272
import EntryProof
import Frontier273
import OrbitScreen
import FreePrefix
import ReverseCut
import SparseChain
import Frontier265
import HeadSharp
import CombinedFrontier
import DirectedTriple
import EarlyMixed
import GapPairs
import PhaseWitness
import SharpSix
import ResetDeadline
#print axioms Repeat84.step
#print axioms Repeat84.tile_shift
#print axioms Repeat84.period
#print axioms Repeat84.allOdd
#print axioms Repeat84.clock_read
#print axioms Repeat84.unique_prefix
#print axioms Repeat84.deadline
#print axioms Repeat84.unmatched_deadline
#print axioms Repeat84.realized
#print axioms Repeat84.forced_bit
#print axioms Repeat84.six_sharp
#print axioms Repeat84.allShort
#print axioms Repeat84.short_bound
#print axioms Repeat84.reset_forced
#print axioms Repeat84.must_switch
#print axioms Repeat84.eight_sharp
#print axioms Frame80.failure_iff
#print axioms PhaseStep.exact_search
#print axioms PhaseStep.count

namespace Repeat84
example : [s1, s3, s5, s7, s9, s11, s13, s15, s17, s19, s21, s23, s25, s27, s29, s31, s33, s35, s37, s39, s41, s43, s45, s47, s49, s51, s53, s55, s57, s59, s61, s63, s65, s67, s69, s71, s73, s75, s77, s79, s81, s83].flatten.length = 241 := by decide +kernel
example : [t1, t3, t5, t7, t9, t11, t13, t15, t17, t19, t21, t23, t25, t27, t29, t31, t33, t35, t37, t39, t41, t43, t45, t47, t49, t51, t53, t55, t57, t59, t61, t63, t65, t67, t69, t71, t73, t75, t77, t79, t81, t83].flatten.length = 564 := by decide +kernel
end Repeat84

#print axioms MixedClock.repeat_from
#print axioms MixedClock.deadline
#print axioms MixedClock.six
#print axioms MixedClock.ten
#print axioms MixedClock.sixTen
#print axioms MixedClock.tenSix
#print axioms MixedClock.finite_both
#print axioms MixedClock.both
#print axioms MixedClock.window

#print axioms MixedClock.early
#print axioms MixedClock.coded

#print axioms PackedHeads.through256
#print axioms PackedHeads.sharp
#print axioms HeadOrbit.uniform
#print axioms HeadOrbit.sharp
#print axioms HeadOrbit.firstTen
#print axioms MixedClock.triple_window
#print axioms MixedClock.both_directions
#print axioms Frame80.combined_failure
#print axioms Frame80.directed_failure

#print axioms Frame80.synchronized
#print axioms MixedClock.paired
#print axioms MixedClock.flanks
#print axioms MixedClock.four_iff
#print axioms MixedClock.sparse_windows
#print axioms MixedClock.low
#print axioms MixedClock.recurrence_iff
#print axioms MixedClock.mass_split
#print axioms MixedClock.screen_hit
#print axioms MixedClock.four_screens
#print axioms PackedHeads.through264
#print axioms PackedHeads.screens
#print axioms PackedHeads.sharp264
#print axioms Frame80.frontier265
#print axioms Frame80.mass_iff_screens

#print axioms MixedClock.fork_window
#print axioms MixedClock.machine_deadline
#print axioms MixedClock.mixed_deadline
#print axioms Frame80.mixed_frontier
#print axioms Frame80.sourced_slide
#print axioms Frame80.block_iff
#print axioms MixedClock.same_word
#print axioms MixedClock.tight
#print axioms MixedClock.after_tail
#print axioms MixedClock.break_four
#print axioms MixedClock.break_mass

#print axioms Frame80.cut8
#print axioms Frame80.link_break
#print axioms Frame80.forced_face
#print axioms Frame80.delayed_merge
#print axioms Frame80.finite_delay
#print axioms Frame80.reverse_tens
#print axioms Frame80.no_short_link
#print axioms Frame80.all_final_positions

#print axioms ChainPrefix.through317
#print axioms ChainPrefix.sharp
#print axioms ChainPrefix.break317
#print axioms ChainPrefix.block_square_iff
#print axioms FiniteRun.bounds
#print axioms FiniteRun.common16
#print axioms FiniteRun.mass_iff
#print axioms FiniteRun.required
#print axioms FreePrefix.construct
#print axioms FreePrefix.pair
#print axioms FreePrefix.screen_floor
#print axioms FreePrefix.chain_floor
#print axioms FreePrefix.unrestricted_floor
#print axioms HeadEntry.every_width
#print axioms HeadEntry.necessary
#print axioms PackedHeads.through272
#print axioms PackedHeads.screens272
#print axioms PackedHeads.sharp272
#print axioms Frame80.frontier273
#print axioms ResetCount.total
#print axioms ResetCount.minimum
#print axioms ResetCount.exact_iff
#print axioms ResetCount.cap
#print axioms ResetCount.pack
#print axioms ResetCount.break_short
#print axioms ResetCount.chain
#print axioms ResetCount.force
#print axioms ResetCount.mass_iff
#print axioms ResetCount.construct
#print axioms ResetCount.floor
#print axioms ResetCount.break_at
#print axioms ResetCount.break_chain
#print axioms ResetCount.delay
#print axioms ResetCount.missing_iff
#print axioms EndpointBand.ready
#print axioms EndpointBand.routes
#print axioms Endpoint.phase
#print axioms Endpoint.all_or_none
#print axioms Endpoint.force
#print axioms Endpoint.nested
#print axioms Endpoint.abundance
#print axioms Endpoint.maximal
#print axioms Endpoint.test_iff
#print axioms Endpoint.mass_iff
#print axioms Endpoint.pairRoutes
#print axioms Endpoint.recover
#print axioms Endpoint.common
#print axioms Endpoint.double
#print axioms Endpoint.pair_iff
#print axioms Endpoint.pair_floor
#print axioms Endpoint.trillion
#print axioms Endpoint.probe_mem
#print axioms Endpoint.probe_dead
#print axioms Endpoint.window
#print axioms Endpoint.sharp_probe
#print axioms WaveReturn.returns
#print axioms WaveReturn.transfer
#print axioms WaveReturn.drop_run
#print axioms WaveReturn.mixed_probe
#print axioms WaveReturn.sharp_mixed
#print axioms Endpoint.excludes_menu
#print axioms Endpoint.forced
#print axioms Endpoint.uncovered
#print axioms Endpoint.first_free
#print axioms Endpoint.tails_iff
#print axioms Endpoint.covered_iff
#print axioms Endpoint.all_phases
#print axioms Endpoint.escape
#print axioms Endpoint.arbitrarily_large
#print axioms Endpoint.forecast_iff
#print axioms Endpoint.distinct
#print axioms Endpoint.clear_block
#print axioms Endpoint.all_residues
#print axioms Endpoint.short_survivors
#print axioms Endpoint.block_iff
#print axioms Endpoint.moving
#print axioms Endpoint.every_large_width
#print axioms Endpoint.combined_block
#print axioms Endpoint.additive
