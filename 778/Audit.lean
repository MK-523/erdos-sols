import Erdos778.Assemble
import Erdos778.StrongTen
import Erdos778.FourThreshold
import Erdos778.ExactRoot
import Erdos778.Paired
import Erdos778.BlockNine
import Erdos778.Jump
import Erdos778.Attack
import Erdos778.Collision
import Erdos778.Star
import Erdos778.ExecAgree
import Erdos778.Openings
import Erdos778.Ten
import Erdos778.Board
import Erdos778.Fork
import Erdos778.Replay
import Erdos778.Mirror
import Erdos778.Potential

open Erdos778
#print axioms firstWins_iff
#print axioms no_two_clique_lead
#print axioms bob_control
#print axioms critical_replies
#print axioms raised_cliques_inter
#print axioms Mirror.red_split
#print axioms Mirror.red_other_fixed
#print axioms Mirror.static_obstruction
#print axioms potential_blocks
#print axioms ramsey34_ge
#print axioms score_floor_iff
#print axioms cliqueTargets_cover
#print axioms potential_leaf
#print axioms nine_leaf
#print axioms defend_perm
#print axioms check_table
#print axioms nine_pairs_leaf
#print axioms Replay.replay_sound

#print axioms Bits.decode_claim
#print axioms Bits.hasFour_sound
#print axioms Bits.red_all
#print axioms Bits.blue_one
#print axioms red_reply_leaf
#print axioms blue_four_leaf
#print axioms immediate_leaf
#print axioms fork_leaf
#print axioms Bits.stats_potential
#print axioms Bits.stats_exposure
#print axioms Bits.maxExposure_le_gain
#print axioms Bits.relabel_spec
#print axioms Bits.guard5_sound
#print axioms Bits.opening_sound
#print axioms Bits.openings
#print axioms fast_iff
#print axioms grant_all
#print axioms star_second
#print axioms star_replies
#print axioms Collision.necessary

#print axioms Attack.sound
#print axioms Jump.shadow_second
#print axioms Jump.distance_two
#print axioms Jump.simultaneous
#print axioms Replay.replay_blocks_four
#print axioms Jump.separates_nine
#print axioms Jump.reverse_shadow
#print axioms Jump.core_first_iff
#print axioms Jump.defeats_pairs_of_check
#print axioms Bits.strong_ten
#print axioms Rooted.four_threshold
#print axioms Rooted.build_rooted_four
#print axioms Rooted.first_iff_of_check
#print axioms Rooted.second_iff_of_check
#print axioms RootBlock.sound
#print axioms combine
#print axioms Local.sound
#print axioms Local.assemble
