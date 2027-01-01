import JPreservationBridgeDefaultFall
import JPreservationSwitchDefaultA
import JPreservationSwitchDefaultSelect
import JPreservationSwitchDefaultContinue

/-!
The A_5 continuation stops at a control transfer. If it reaches
default, the JSCert default_5 rule discards the accumulated value
even when the default list is empty. See JsPrettyRules.v 587–638.
-/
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

def through (m : Mark) (d : Segment) (tail : Rows) : Mark :=
  if m.mode = .ordinary then selected (marked d tail) else m

def walked (m : Mark) (xs : Rows) (d : Segment) (tail : Rows) : Mark :=
  through (m.next (selected (trail xs))) d tail

theorem carry (h : Start cfg st cx) (v : Selector)
    (x : Segment) (xs : Rows) (d : Segment) (tail : Rows)
    (m : Mark) (normal : m.mode = .ordinary)
    (next : ∀ (n : Mark), n.mode = .ordinary →
      Exact cfg st cx (F.stat_switch_default_A_1_6 F.true_0 v.raw (n.hold st h.state)
        (table h xs) (d.body h) (table h tail)) ((walked n xs d tail).out st h.state)) :
    Exact cfg st cx (F.stat_switch_default_A_4_6 (m.hold st h.state) v.raw
      (x.body h) (table h xs) (d.body h) (table h tail))
      ((walked (m.next x.mark) xs d tail).out st h.state) := by
  have q := table_clean h xs
  have t := table_clean h tail
  refine a_body v.clean (m.clean h.state) (x.clean h) q (d.clean h) t (x.exact h) ?_
  have flag := (m.step x.mark normal).1
  by_cases hit : x.mark.mode = .ordinary
  · exact a_normal v.clean (m.clean h.state) (x.mark.regular h.state hit) q
      (d.clean h) t (m.updated x.mark normal) (next _ (flag.trans hit))
  · have stop : (m.next x.mark).mode ≠ .ordinary := fun eq => hit (flag.symm.trans eq)
    rw [walked,(m.next x.mark).skip _ stop,through,ite_eq_right stop]
    apply a_jump v.clean (m.safe _) (x.mark.jump h.state hit) q (d.clean h) t
    exact congrArg (done st.val) (m.filled x.mark normal)

theorem matched (h : Start cfg st cx) (v : Selector)
    (xs : Rows) (d : Segment) (tail : Rows)
    (m : Mark) (normal : m.mode = .ordinary) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.true_0 v.raw (m.hold st h.state)
      (table h xs) (d.body h) (table h tail)) ((walked m xs d tail).out st h.state) := by
  induction xs generalizing m with
  | nil =>
    change Exact _ _ _ _ ((through (m.next blank) d tail).out st h.state)
    rw [Mark.right,through,ite_eq_left normal]
    exact a_found v.clean (m.clean h.state) (d.clean h) (table_clean h tail)
      (enter_default h v _ (m.clean h.state) d tail)
  | cons x xs ih =>
    change Exact _ _ _ _
      ((through (m.next (x.body.mark.next (selected (trail xs)))) d tail).out st h.state)
    rw [← Mark.assoc]
    exact a_follow v.clean (m.clean h.state) x.key.source.clean (x.body.clean h)
      (table_clean h xs) (d.clean h) (table_clean h tail)
      (carry h v x.body xs d tail m normal ih)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
