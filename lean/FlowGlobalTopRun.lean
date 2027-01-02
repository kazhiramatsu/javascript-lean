import FlowGlobalTopScope
import FlowGlobalTopAccess

/-!
Compute the final store from the selected script operation.
The source profile compares natural literals exactly, in addition to
comparing the corresponding Number values in the VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

def profile : Script → Option Bool
  | .self _ | .visible _ => none
  | .assign .. => some false
  | .inner _ => some true

def last : Script → Store
  | .self _ => blank
  | .visible _ => GlobalTop.live 0
  | .assign decl n .. => if decl then namedX decl n else blank
  | .inner _ => final

def checkCalls (strict : Bool) (calls : Nat) : Code Store Unit :=
  (observe strict false).bind fun measured =>
    require (number calls = measured ∧ calls = 0) (.done ())

theorem calls_iff :
    Trace (checkCalls strict n) blank () t ↔ n = 0 ∧ t = GlobalTop.live 0 := by
  have counted : effect (observe strict false) blank = some (number 0,GlobalTop.live 0) :=
    trace_iff.mp (observe_iff.mpr ⟨rfl,rfl⟩)
  rw [Trace,store_trace,checkCalls,store_continue counted,finished]
  exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨congrArg number a.1,a.1⟩,a.2⟩⟩

def run (strict : Bool) : Script → Code Store Unit
  | .self answer => (self strict).bind fun value => require (value = answer) (.done ())
  | .assign decl n expected answer => erase decl n expected answer
  | .visible calls => checkCalls strict calls
  | .inner zone => scopedBody zone

theorem run_iff :
    mode = profile p ∧ Trace (run strict p) blank () t ↔
      GlobalTop.approved mode p = true ∧ t = last p := by
  cases p with
  | self expected =>
    have yes : effect (self strict) blank = some (true,blank) := rfl
    rw [Trace,store_trace,run,store_continue yes,finished,profile,last,
      GlobalTop.approved,Bool.and_eq_true,eq_comm (a:=true),and_assoc]
    cases mode with
    | none => exact ⟨fun a => ⟨rfl,a.2⟩,fun a => ⟨rfl,a.2⟩⟩
    | some s => exact ⟨(fun a => nomatch a.1),fun a => nomatch a.1⟩
  | assign decl n expected answer =>
    rw [run,erase_iff,GlobalTop.approved,decide_eq_true_eq,profile,last,and_assoc,and_assoc]
  | visible calls =>
    rw [run,calls_iff,GlobalTop.approved,Bool.and_eq_true,decide_eq_true_eq,profile,last,and_assoc]
    cases mode with
    | none => exact ⟨fun a => ⟨rfl,a.2⟩,fun a => ⟨rfl,a.2⟩⟩
    | some s => exact ⟨(fun a => nomatch a.1),fun a => nomatch a.1⟩
  | inner zone =>
    rw [profile,last,Trace,store_trace,run,scoped_run,Option.some.injEq,
      GlobalTop.approved,decide_eq_true_eq,eq_comm (a:=final)]

end JsProof.Test262.GlobalTopComposition
