import JSourceForSpinClauses
import JPreservationForRound

/-! One completed iteration preserves valid stores and strictly lowers any finite proof of a loop result. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}
open ForLoop (some_clean some_value optional_inj receipt_clean invert false_receipt reply_ok)
open Local (Evaluation)
variable {next : E .t_state} {atomExpr observed : T}
variable {entry middle : E .t_state}

def Spin.Turn (cfg : Input) (cx : E .t_execution_ctx) (labs : Switch.Labels)
    (guard change : E (.opt .t_expr)) (p : E .t_stat)
    (st : E .t_state) (m : Switch.Saved) (post : E .t_state) (slot : Switch.Saved) : Prop :=
  labs.val.ok = true ∧ p.val.ok = true ∧ m.val.ok = true ∧ slot.val.ok = true ∧
  ∃ entry middle prior r, Spin.Check cfg cx st guard entry ∧
    Exact cfg entry cx p prior ∧ Switch.Report middle prior r ∧
    slot.val = Loop.update m.val r ∧
    (Loop.ordinary r = true ∨ Loop.skip labs.val r = true) ∧
    Spin.Update cfg cx middle change post

theorem Spin.Turn.final (step : Spin.Turn cfg cx labs guard change p st m post slot) :
    StateOK post.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,report,_,_,update⟩ := step
  cases update with
  | omitted => exact report.state
  | executed ran => exact ran.final

theorem Spin.Turn.prepend (step : Spin.Turn cfg cx labs guard change p st m post slot)
    (tail : Exact cfg post cx (F.stat_for_2_5 labs slot guard change p) out) :
    Exact cfg st cx (F.stat_for_2_5 labs m guard change p) out := by
  obtain ⟨hl,hp,hm,hs,first,_,_,_,check,body,report,save,repeatable,update⟩ := step
  have inc := update.prepend hl hs check.clean hp tail
  have again := ForLoop.again hl hs check.clean update.clean hp report repeatable inc
  have returned := ForLoop.pending (st:=first) hl hm check.clean update.clean hp report save again
  exact check.prepend hl hm update.clean hp
    (ForLoop.body hl hm check.clean update.clean hp body returned)

theorem Spin.Turn.peel (step : Spin.Turn cfg cx labs guard change p st m post slot)
    (run : Control.Bounded cfg (n+6) (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    Control.Bounded cfg n (.stat post cx (F.stat_for_2_5 labs slot guard change p) out) := by
  obtain ⟨hl,hp,hm,hs,_,_,_,_,check,body,report,save,repeatable,update⟩ := step
  have entered := check.lower hl hm update.clean hp run
  have returned := Spin.body hl hm check.clean update.clean hp body entered
  have pending := Spin.pending hl hm check.clean update.clean hp report save returned
  have again := Spin.again hl hs check.clean update.clean hp report repeatable pending
  exact update.lower hl hs check.clean hp again

theorem Spin.Turn.lower (step : Spin.Turn cfg cx labs guard change p st m post slot)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    Control.Bounded cfg n (.stat post cx (F.stat_for_2_5 labs slot guard change p) out) :=
  step.peel run.grow.grow.grow.grow.grow

theorem Spin.Turn.necessary (step : Spin.Turn cfg cx labs guard change p st m post slot)
    (run : Execution.Derives cfg (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    Execution.Derives cfg (.stat post cx (F.stat_for_2_5 labs slot guard change p) out) := by
  obtain ⟨_,bound⟩ := bounded_iff.mp run
  exact (step.lower bound.grow).erase

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Turn.final
#print axioms JsProof.JSCert.Source.Spin.Turn.prepend
#print axioms JsProof.JSCert.Source.Spin.Turn.peel
#print axioms JsProof.JSCert.Source.Spin.Turn.lower
#print axioms JsProof.JSCert.Source.Spin.Turn.necessary
