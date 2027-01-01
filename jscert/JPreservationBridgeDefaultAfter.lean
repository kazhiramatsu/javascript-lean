import JPreservationBridgeDefaultFall
import JPreservationSwitchDefaultMatch

/-! A match after default starts at that case. On a miss, the
    JSCert B_1_nil rule enters default with an empty suffix. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases
open Switch.Defaults

def after (d : Segment) : Rows → Mark
  | [] => selected (marked d [])
  | x :: xs => selected (trail (x :: xs))

theorem after_hit (h : Start cfg st cx) (d : Segment) (xs : Rows) (m : Mark) :
    Exact cfg st cx (F.stat_switch_default_B_4_3 (m.out st h.state) (d.body h) (table h xs))
      ((m.next (selected (trail xs))).out st h.state) := by
  by_cases normal : m.mode = .ordinary
  · exact b_normal (m.regular h.state normal) (d.clean h) (table_clean h xs)
      (falling h xs m normal)
  · rw [m.skip _ normal]
    exact b_jump (m.jump h.state normal) (d.clean h) (table_clean h xs)

theorem after_search (h : Start cfg st cx) (v : Selector) (d : Segment) (xs : Rows) :
    Exact cfg st cx (F.stat_switch_default_B_1_4 v.raw F.resvalue_empty_0 (d.body h) (table h xs))
      ((after d (pick v xs)).out st h.state) := by
  have clean : F.resvalue_empty_0.val.ok = true := by
    rw [Switch.empty_val]
    exact Normal.clean (s := st.val) .empty h.state
  induction xs with
  | nil =>
    exact b_end v.clean clean (d.clean h) (enter_default h v _ clean d [])
  | cons x xs ih =>
    have queue := table_clean h xs
    have active := x.body.clean h
    have read := x.key.fetched h
    refine b_more v.clean clean active (d.clean h) queue read ?_
    rw [pick]
    by_cases hit : x.key.value = v.value
    · rw [ite_eq_left hit]
      exact b_test h.state v.clean read.value clean active (d.clean h) queue (Selector.yes hit)
        (b_hit v.clean clean active (d.clean h) queue (x.body.exact h)
          (after_hit h d xs x.body.mark))
    · rw [ite_eq_right hit]
      exact b_test h.state v.clean read.value clean active (d.clean h) queue (Selector.no hit)
        (b_miss v.clean clean active (d.clean h) queue ih)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
