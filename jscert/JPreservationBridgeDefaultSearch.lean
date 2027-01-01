import JPreservationBridgeDefaultAfter
import JPreservationBridgeDefaultWalk

/-! Assemble the full search in the source order: A, B, then default
    on a double miss. The first match commits to that suffix. -/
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

def legacy (v : Selector) (d : Segment) (tail : Rows) : Rows → Mark
  | [] => after d (pick v tail)
  | x :: xs => through (selected (trail (x :: xs))) d tail

theorem before_search (h : Start cfg st cx) (v : Selector)
    (xs : Rows) (d : Segment) (tail : Rows) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.false_0 v.raw F.resvalue_empty_0
      (table h xs) (d.body h) (table h tail)) ((legacy v d tail (pick v xs)).out st h.state) := by
  have init : F.resvalue_empty_0 = blank.hold st h.state := Subtype.ext Switch.empty_val
  have clean : F.resvalue_empty_0.val.ok = true := init.symm ▸ blank.clean h.state
  have t := table_clean h tail
  have mid := d.clean h
  induction xs with
  | nil =>
    exact a_absent v.clean clean mid t (after_search h v d tail)
  | cons x xs ih =>
    have q := table_clean h xs
    have active := x.body.clean h
    have read := x.key.fetched h
    refine a_more v.clean clean active q mid t read ?_
    rw [pick]
    by_cases hit : x.key.value = v.value
    · rw [ite_eq_left hit]
      refine a_test h.state v.clean read.value clean active q mid t (Selector.yes hit)
        (a_hit v.clean clean active q mid t ?_)
      have run := carry h v x.body xs d tail blank rfl (matched h v xs d tail)
      rw [← init, Mark.left] at run
      exact run
    · rw [ite_eq_right hit]
      exact a_test h.state v.clean read.value clean active q mid t (Selector.no hit)
        (a_miss v.clean clean active q mid t ih)

theorem default_runs (h : Start cfg st cx) (v : Selector)
    (xs : Rows) (d : Segment) (tail : Rows) :
    Exact cfg st cx (F.stat_switch_3 plain v.code
      (F.switchbody_withdefault_3 (table h xs) (d.body h) (table h tail)))
      ((legacy v d tail (pick v xs)).finish.out st h.state) := by
  have read := v.fetched h
  have a := table_clean h xs
  have b := d.clean h
  have c := table_clean h tail
  have body : (F.switchbody_withdefault_3 (table h xs) (d.body h) (table h tail)).val.ok = true := by
    rw [Switch.default_body a b c,T.ok]
    exact three_ok a b c
  exact Switch.dispatch read plain_clean body
    (Switch.default_begin h.state read.value plain_clean a b c
      (before_search h v xs d tail) (Mark.finished _ h))

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
