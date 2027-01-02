import FlowClassRegExpSplitCollect

/-! Full @@split dispatch. Non-object receivers fail before conversion.
    Insert the sticky flag only in the argument to the constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open RegExpMatchAll (Matcher)
open ReplacementSchedule (proceed)
variable {S Q R : Type} {sys : System (Heap S) Q R}

variable {m : Table S Q R} {ops : RegExpSplit.Ops S}

def invoke (m : Table S Q R) (ops : RegExpSplit.Ops S) (recv arg lim : Objects.Value) :
    Code S Q R Objects.Value :=
  match recv with
  | .object i => PatternClone.enter m.realm ops.realm i arg RegExpSplit.sticky
      (fun s flags => collect m ops s flags lim)
  | _ => .done .typeError

theorem invoke_iff (ok : Valid sys m ops) (recv arg lim) :
    Implements sys (invoke m ops recv arg lim) (fun h => RegExpSplit.run ops h recv arg lim) := by
  cases recv with
  | object i =>
    exact PatternClone.enter_iff ok.realm i arg RegExpSplit.sticky
      (fun s flags => collect m ops s flags lim)
      (f := fun s flags => RegExpSplit.collect ops s flags lim)
      (fun s flags r => collect_iff ok s flags lim r)
  | _ => exact Implements.done _

theorem applied (ok : Valid sys m ops) {h recv arg lim answer t} :
    Runs sys (invoke m ops recv arg lim) h answer t ↔
      RegExpSplit.Applied ops h recv arg lim (answer,t) :=
  (invoke_iff ok recv arg lim).trans RegExpSplit.run_iff

theorem trace {expansion : Expansion (Heap S) Q R}
    (ok : Valid (plain expansion) m ops) {h recv arg lim answer t} :
    VM.Trace expansion (VM.start (invoke m ops recv arg lim) h) (VM.start (.done answer) t) ↔
      RegExpSplit.Applied ops h recv arg lim (answer,t) :=
  VM.execution_iff.trans (applied ok)

end JsProof.Flow.SplitSchedule
