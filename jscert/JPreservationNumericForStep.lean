import JPreservationNumericForStart
import JPreservationForRound
import JPreservationLocalStatement

/-!
A round consumes a targeted break before the update. A normal result or
a matching continue evaluates the update in the body's final state.
In particular the accumulated value and the counter are independent.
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

variable {r : T} {bound : Nat} {old : Saved}

theorem body_step (h : Effect cfg st.val cx.val stmt.val mid.val r) :
    ∃ o, Exact cfg st cx stmt o ∧ Report mid o r := by
  obtain ⟨o,eq,run⟩ := Runs.project (s := st) (c := cx) (e := stmt) h.witness
  exact ⟨o,⟨run,fun d => Subtype.ext ((h.force (Control.run d)).trans eq.symm)⟩,
    h.final,h.result,eq⟩

theorem take_break (hl : labs.val.ok = true)
    (read : Branch.Test cfg st.val cx.val (comparisonGuard key.val bound) st.val true)
    (body : Effect cfg st.val cx.val stmt.val mid.val (result "break"))
    (finish : Regular mid out slot) (target : Loop.stop labs.val (result "break") = true) :
    Exact cfg st cx (roundCode labs slot name bound stmt) out := by
  have hg := (guard_syntax name bound).clean
  have test := ForLoop.some_clean (e := condition name bound) hg
  have inc := ForLoop.some_clean (e := stepper name) (increment_source name).clean
  have hm := finish.value.clean finish.state
  have hp := body.source.clean
  obtain ⟨_,first,report⟩ := body_step body
  apply ForLoop.tested hl hm inc hp (next := st) read
  apply ForLoop.active hl hm hg inc hp read.final
  apply ForLoop.body hl hm test inc hp first
  apply ForLoop.pending hl hm test inc hp report (v := slot) (by rfl)
  apply ForLoop.consume hl test inc hp (report.result.clean report.state) finish
  exact (Loop.stop_iff (x := report.record) (labs := labs) report.state report.result hl).mpr target

theorem take_step (hl : labs.val.ok = true) (hm : old.val.ok = true)
    (keep : slot.val.ok = true)
    (read : Branch.Test cfg st.val cx.val (comparisonGuard key.val bound) st.val true)
    (body : Effect cfg st.val cx.val stmt.val mid.val r)
    (save : slot.val = Loop.update old.val r)
    (repeatable : Loop.ordinary r = true ∨ Loop.skip labs.val r = true)
    (update : Evaluation cfg mid cx (increment key.val) post v)
    (tail : Exact cfg post cx (roundCode labs slot name bound stmt) out) :
    Exact cfg st cx (roundCode labs old name bound stmt) out := by
  obtain ⟨_,first,report⟩ := body_step body
  exact ForLoop.prepend (test := condition name bound) hl hm keep body.source.clean
    read first report save repeatable update tail

end JsProof.JSCert.Typed.Invariant.Numeric
