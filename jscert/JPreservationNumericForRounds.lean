import JPreservationNumericForLast

/-!
Two rounds of an ordinary counted loop. The premises describe only
the two visits to the body, not a trace of the whole loop. The second
visit may allocate an environment, so its state relation is separate
from the frame of a counter write.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

open Switch (Exact Saved Report Regular Labels)
variable {labs : Labels} {stmt : Stmt} {slot : Saved} {name : Name key.val} {prior : Out}

def rounds (key : T) (labs body : T) :=
  T.node "stat_for_var" [labs,Local.initializedList key (literal (.ofNat 0)),
    present (comparisonGuard key 2),present (increment key),body]

theorem loopCode_eq (hl : labs.val.ok = true) (hp : Source .t_stat stmt.val)
    (named : Name key.val) :
    (loopCode labs key named 2 stmt).val = rounds key.val labs.val stmt.val := by
  have init : Source (.seq Local.itemType) (initialItems key (.ofNat 0)).val := by
    rw [initialItems_eq named]
    exact .cons (.pair (.text named) (.some (literal_ok _))) .nil
  have guard := guard_syntax named 2
  have step := increment_source named
  change op {} "stat_for_var" [labs.val,(initialItems key (.ofNat 0)).val,
    (F.Some_1 (condition named 2)).val,(F.Some_1 (stepper named)).val,stmt.val] = _
  rw [ForLoop.some_value (e := condition named 2) guard.clean,
    ForLoop.some_value (e := stepper named) step.clean]
  apply Eq.trans (node_eq r930 (Catch.five_ok hl init.clean
    (Source.some guard).clean (Source.some step).clean hp.clean))
  rw [initialItems_eq named]
  rfl

theorem rounds_source (h : Source (.seq .t_label) l) (hp : Source .t_stat a)
    (named : Name b) : Source .t_stat (rounds b l a) :=
  .node rfl (.group29 .stat_for_var_5) r930 (.args h
    (.args (.cons (.pair (.text named) (.some (literal_ok _))) .nil)
      (.args (.some (guard_syntax named 2)) (.args (.some (increment_source named))
        (.args hp .noArgs)))))

end JsProof.JSCert.Typed.Invariant.Numeric
