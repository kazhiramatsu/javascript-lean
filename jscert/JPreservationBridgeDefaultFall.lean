import JPreservationBridgeSwitchRead
import JPreservationSwitchDefaultFall
import JPreservationSwitchDefaultMerge

/-! The first statement list of a default arm is run without carrying
    over the previous value. Subsequent lists update the accumulator. -/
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

def marked (d : Segment) (tail : Rows) : Path := (none,d) :: trail tail

theorem d_end (h : Start cfg st cx) (m : Mark) (normal : m.mode = .ordinary) :
    Exact cfg st cx (F.stat_switch_default_7_2 (m.hold st h.state) F.nil_0) (m.out st h.state) :=
  Switch.Defaults.fall_end (m.regular h.state normal)

theorem falling (h : Start cfg st cx) (xs : Rows) (m : Mark) (normal : m.mode = .ordinary) :
    Exact cfg st cx (F.stat_switch_default_7_2 (m.hold st h.state) (table h xs))
      ((m.next (selected (trail xs))).out st h.state) := by
  induction xs generalizing m with
  | nil =>
    change Exact _ _ _ _ ((m.next blank).out st h.state)
    rw [Mark.right]
    exact d_end h m normal
  | cons x xs ih =>
    change Exact _ _ _ _ ((m.next (x.body.mark.next (selected (trail xs)))).out st h.state)
    rw [← Mark.assoc]
    refine Switch.Defaults.fall_next (m.clean h.state) x.key.source.clean (x.body.clean h)
      (table_clean h xs) (x.body.exact h) ?_
    by_cases normalBody : x.body.mark.mode = .ordinary
    · have next := ih (m.next x.body.mark) (((m.step x.body.mark normal).1).trans normalBody)
      exact Switch.Defaults.fall_normal (m.clean h.state) (x.body.mark.regular h.state normalBody)
        (table_clean h xs) (m.updated x.body.mark normal) next
    · have stop : (m.next x.body.mark).mode ≠ .ordinary :=
        fun eq => normalBody (((m.step x.body.mark normal).1).symm.trans eq)
      rw [(m.next x.body.mark).skip _ stop]
      apply Switch.Defaults.fall_jump (m.safe _) (x.body.mark.jump h.state normalBody) (table_clean h xs)
      exact congrArg (done st.val) (m.filled x.body.mark normal)

theorem entering (h : Start cfg st cx) (xs : Rows) (m : Mark) :
    Exact cfg st cx (F.stat_switch_default_6_2 (m.out st h.state) (table h xs))
      ((m.next (selected (trail xs))).out st h.state) := by
  by_cases normal : m.mode = .ordinary
  · exact Switch.Defaults.first_normal (m.regular h.state normal) (table_clean h xs)
      (falling h xs m normal)
  · rw [m.skip _ normal]
    exact Switch.Defaults.first_jump (m.jump h.state normal) (table_clean h xs)


theorem enter_default (h : Start cfg st cx) (v : Selector) (m : Switch.Saved)
    (hm : m.val.ok = true) (d : Segment) (tail : Rows) :
    Exact cfg st cx (F.stat_switch_default_5_4 v.raw m (d.body h) (table h tail))
      ((selected (marked d tail)).out st h.state) :=
  enter v.clean hm (d.clean h) (table_clean h tail) (d.exact h)
    (entering h tail d.mark)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
