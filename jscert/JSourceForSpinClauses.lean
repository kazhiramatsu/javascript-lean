import JSourceForSpinUpdate

/-! Both missing and executed clauses can participate in a completed iteration. -/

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

inductive Spin.Check (cfg : Input) (cx : E .t_execution_ctx) (st : E .t_state) :
    E (.opt .t_expr) → E .t_state → Prop where
  | omitted : Spin.Check cfg cx st F.None_0 st
  | holds {e : E .t_expr} {next : E .t_state}
      (test : Branch.Test cfg st.val cx.val e.val next.val true) :
      Spin.Check cfg cx st (F.Some_1 e) next

inductive Spin.Update (cfg : Input) (cx : E .t_execution_ctx) (st : E .t_state) :
    E (.opt .t_expr) → E .t_state → Prop where
  | omitted : Spin.Update cfg cx st F.None_0 st
  | executed {expr value : T} {next : E .t_state} (ran : Evaluation cfg st cx expr next value) :
      Spin.Update cfg cx st (F.Some_1 ran.expr) next

theorem Spin.Check.clean (h : Spin.Check cfg cx st guard entry) : guard.val.ok = true := by
  cases h with
  | omitted => exact no_init_clean
  | holds test => exact some_clean test.source.clean

theorem Spin.Update.clean (h : Spin.Update cfg cx middle change post) : change.val.ok = true := by
  cases h with
  | omitted => exact no_init_clean
  | executed ran => exact some_clean ran.source.clean

theorem Spin.Check.lower (h : Spin.Check cfg cx st guard entry)
    (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    Control.Bounded cfg n (.stat entry cx (F.stat_for_4_5 labs m guard change p) out) := by
  cases h with
  | omitted => exact Spin.unchecked hl hm hc hp run
  | holds test =>
    have receipt := Spin.tested hl hm hc hp test run
    exact Spin.active hl hm test.source.clean hc hp test.final receipt.grow

theorem Spin.Update.lower (u : Spin.Update cfg cx middle change post)
    (hl : labs.val.ok = true) (hs : slot.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (run : Control.Bounded cfg (n+1) (.stat middle cx (F.stat_for_8_5 labs slot guard change p) out)) :
    Control.Bounded cfg n (.stat post cx (F.stat_for_2_5 labs slot guard change p) out) := by
  cases u with
  | omitted => exact Spin.no_update hl hs hg hp run
  | executed ran => exact Spin.increment hl hs hg hp ran run

theorem Spin.Check.prepend (h : Spin.Check cfg cx st guard entry)
    (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (body : Exact cfg entry cx (F.stat_for_4_5 labs m guard change p) out) :
    Exact cfg st cx (F.stat_for_2_5 labs m guard change p) out := by
  cases h with
  | omitted => exact ForLoop.unchecked hl hm hc hp body
  | holds test =>
    exact ForLoop.tested hl hm hc hp test
      (ForLoop.active hl hm test.source.clean hc hp test.final body)

theorem Spin.Update.prepend (u : Spin.Update cfg cx middle change post)
    (hl : labs.val.ok = true) (hs : slot.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (tail : Exact cfg post cx (F.stat_for_2_5 labs slot guard change p) out) :
    Exact cfg middle cx (F.stat_for_8_5 labs slot guard change p) out := by
  cases u with
  | omitted => exact ForLoop.no_update hl hs hg hp tail
  | executed ran => exact ForLoop.increment hl hs hg hp ran tail

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Check.clean
#print axioms JsProof.JSCert.Source.Spin.Update.clean
#print axioms JsProof.JSCert.Source.Spin.Check.lower
#print axioms JsProof.JSCert.Source.Spin.Update.lower
#print axioms JsProof.JSCert.Source.Spin.Check.prepend
#print axioms JsProof.JSCert.Source.Spin.Update.prepend
