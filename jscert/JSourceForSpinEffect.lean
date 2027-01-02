import JSourceForSpinInvariant
import JSourcePushGetterBlock

/-! Build a turn from an independently established statement effect. -/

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
variable {count length : Nat} {saved : Switch.Saved}
  {inv : E .t_state → Switch.Saved → Prop}
variable {states : Nat → E .t_state} {values : Nat → Switch.Saved}

theorem Spin.effect (hl : labs.val.ok = true)
    (hm : m.val.ok = true) (hs : slot.val.ok = true)
    (check : Spin.Check cfg cx st guard entry)
    (body : Effect cfg entry.val cx.val p.val middle.val r)
    (save : slot.val = Loop.update m.val r)
    (repeatable : Loop.ordinary r = true ∨ Loop.skip labs.val r = true)
    (update : Spin.Update cfg cx middle change post) :
    Spin.Turn cfg cx labs guard change p st m post slot := by
  obtain ⟨_,_,_,prior,_,_,_,image,_⟩ := body.witness
  have run := (Receiver.statement_iff (a:=p) (st:=entry) (cx:=cx) (post:=middle)
    (out:=prior) body).mpr image
  refine ⟨hl,body.source.clean,hm,hs,entry,middle,prior,r,check,⟨run,?_⟩,
    ⟨body.final,body.result,image⟩,save,repeatable,update⟩
  intro actual evaluated
  exact Subtype.ext ((body.force (Control.run evaluated)).trans image.symm)

theorem Spin.empty_clean : F.resvalue_empty_0.val.ok = true := by
  rw [Switch.empty_val]
  exact Normal.clean .empty initial_typed_state

theorem Spin.Turn.fixed (step : Spin.Turn cfg cx labs guard change p st m st m) :
    Spin.Infinite cfg cx labs guard change p st m :=
  ⟨fun _ => st,fun _ => m,rfl,rfl,fun _ => step⟩

theorem Spin.Turn.stable (first : Spin.Turn cfg cx labs guard change p st m post slot)
    (repeatable : Spin.Turn cfg cx labs guard change p post slot post slot) :
    Spin.Infinite cfg cx labs guard change p st m :=
  repeatable.fixed.prepend first

theorem Spin.forever (hl : labs.val.ok = true)
    (body : Effect cfg st.val cx.val p.val st.val (Concrete.result "normal" emptyRV)) :
    Spin.Infinite cfg cx labs F.None_0 F.None_0 p st F.resvalue_empty_0 := by
  apply Spin.Turn.fixed
  apply Spin.effect hl Spin.empty_clean Spin.empty_clean .omitted body _ (.inl rfl) .omitted
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.effect
#print axioms JsProof.JSCert.Source.Spin.empty_clean
#print axioms JsProof.JSCert.Source.Spin.Turn.fixed
#print axioms JsProof.JSCert.Source.Spin.Turn.stable
#print axioms JsProof.JSCert.Source.Spin.forever
