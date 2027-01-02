import JSourceForSpinFixed
import JPreservationForReview

/-! Both spellings of the guard and ordinary and continue bodies are productive from the initial global state. -/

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

def Spin.test (explicit : Bool) : E (.opt .t_expr) :=
  if explicit then F.Some_1 (Branch.literal true) else F.None_0

theorem Spin.initial (cfg : Input) (strict explicit jump : Bool) :
    let st := F.state_initial_0
    let cx := F.execution_ctx_initial_1 (Branch.bit strict)
    let labels := ForLoop.Reference.labels
    let guard := Spin.test explicit
    ∃ p : E .t_stat, p.val = Loop.bodyOf jump ∧
      Typed.Invariant.Source .t_stat (F.stat_for_5 labels F.None_0 guard F.None_0 p).val ∧
      Spin.Infinite cfg cx labels guard F.None_0 p st F.resvalue_empty_0 ∧
      (∀ o, ¬Execution.Derives cfg (.stat st cx (F.stat_for_5 labels F.None_0 guard F.None_0 p) o)) := by
  intro st cx labels guard
  have context : Typed.Invariant.Context st.val cx.val := initial_typed_context (v:=strict) rfl
  obtain ⟨r,body,again⟩ := Loop.repeating_body (st:=st) (cx:=cx) (execution_projects cfg)
    initial_typed_state context jump
  let p : E .t_stat := ⟨Loop.bodyOf jump,body.statement⟩
  have literal := Branch.literal_test (s:=st) (c:=cx) (execution_projects cfg)
    initial_typed_state context true
  have checked : Spin.Check cfg cx st guard st ∧ Typed.Invariant.Source (.opt .t_expr) guard.val := by
    unfold guard Spin.test
    split
    · refine ⟨.holds literal,?_⟩
      rw [some_value literal.source.clean]
      exact .some literal.source
    · rw [no_init]
      exact ⟨.omitted,.none⟩
  have none : Typed.Invariant.Source (.opt .t_expr) (@F.None_0 .t_expr).val := no_init.symm ▸ .none
  have infinite := Spin.steady (labs:=labels) (p:=p) (middle:=st)
    Loop.plain_source.clean checked.1 body again .omitted Spin.empty_clean
  exact ⟨p,rfl,Spin.loop_source (labs:=labels) (p:=p) Loop.plain_source checked.2 none body.source,
    infinite,infinite.no_statement⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.initial
