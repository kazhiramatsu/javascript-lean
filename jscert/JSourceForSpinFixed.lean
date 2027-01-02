import JSourceForSpinEffect
import JPreservationLoopAlways

/-! A stationary cycle can return a value, perform matching continues, or change the store inside the cycle. -/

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

theorem Spin.repeatable (mode : Loop.mode labs.val r = .again) :
    Loop.ordinary r = true ∨ Loop.skip labs.val r = true := by
  unfold Loop.mode at mode
  split at mode
  · exact .inr (by assumption)
  split at mode
  · cases mode
  split at mode
  · exact .inl (by assumption)
  · cases mode

theorem Spin.steady (hl : labs.val.ok = true)
    (check : Spin.Check cfg cx st guard entry)
    (body : Effect cfg entry.val cx.val p.val middle.val r)
    (mode : Loop.mode labs.val r = .again)
    (update : Spin.Update cfg cx middle change st) (hm : m.val.ok = true) :
    Spin.Infinite cfg cx labs guard change p st m := by
  let saved := Loop.update m.val r
  have normal := Loop.loaded body.final body.result
  have valid : Has .t_resvalue saved ∧ saved.ok = true := by
    unfold saved Loop.update
    split
    · exact ⟨m.property,hm⟩
    · exact ⟨normal.typed body.final,normal.clean body.final⟩
  let slot : Switch.Saved := ⟨saved,valid.1⟩
  have same : slot.val = Loop.update slot.val r := by
    change saved = Loop.update saved r
    unfold saved Loop.update
    split <;> rfl
  exact Spin.Turn.stable
    (Spin.effect hl hm valid.2 check body rfl (Spin.repeatable mode) update (slot:=slot))
    (Spin.effect hl valid.2 valid.2 check body same (Spin.repeatable mode) update)

theorem Spin.loop_source (hl : Typed.Invariant.Source (.seq .t_label) labs.val)
    (hg : Typed.Invariant.Source (.opt .t_expr) guard.val)
    (hc : Typed.Invariant.Source (.opt .t_expr) change.val)
    (hp : Typed.Invariant.Source .t_stat p.val) :
    Typed.Invariant.Source .t_stat (F.stat_for_5 labs F.None_0 guard change p).val := by
  have shape : (F.stat_for_5 labs F.None_0 guard change p).val =
      .node "stat_for" [labs.val,absent,guard.val,change.val,p.val] := by
    change op {} "stat_for" [labs.val,F.None_0.val,guard.val,change.val,p.val] = _
    rw [no_init]
    exact node_eq r920 (Catch.five_ok hl.clean (Typed.Invariant.Source.clean (.none (a:=.t_expr)))
      hg.clean hc.clean hp.clean)
  rw [shape]
  exact .node rfl (.group29 .stat_for_5) r920
    (.args hl (.args .none (.args hg (.args hc (.args hp .noArgs)))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.repeatable
#print axioms JsProof.JSCert.Source.Spin.steady
#print axioms JsProof.JSCert.Source.Spin.loop_source
