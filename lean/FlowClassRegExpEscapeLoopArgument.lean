import FlowClassDenseVisit
import FlowClassRegExpEscapeLoopCompare
import FlowCallbackBoundary

/-! The array scanner supplies receiver, index and element to this arrow.
    Only its first parameter is used. Missing arguments, wrong callable
    identities and failed assertions cannot manufacture a return value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop.LoopFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (V fire fires allocate)
open RegExpEscape (Escaped escapeRefs Env)
open RegExpEscape.EscapeFlow (normal normal_iff)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Objects.ArrayCallback

def assertElement (q : Probe) : V → Code World Unit
  | .primitive (.text s) => matchText q s
  | _ => .blocked "not a string element"

theorem element (q v h) : Confirms h (assertElement q v) (accepts q v) := by
  cases v with
  | primitive d =>
    cases d with
    | text => exact accepts_input ..
    | _ => rfl
  | _ => rfl

def body : Flow.Callback.Entry.Body StringScripts.State Probe := fun q request =>
  match request.args with
  | x :: _ =>
    if request.callback = .object 17 then
      (assertElement q x).bind fun _ => .done (.normal .undef)
    else .blocked "wrong arrow"
  | [] => .blocked "missing arrow argument"

theorem implements (q : Probe) :
    Flow.Callback.Entry.Implements body q (Dense.ops getter 17 (accepts q)) := by
  intro request h
  dsimp only [body,Dense.ops]
  cases request.args with
  | nil => rfl
  | cons x xs =>
    dsimp only
    by_cases correct : request.callback = .object 17
    · rw [ite_eq_left correct,sequence,element]
      cases accepts q x
      · rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (fun yes => Bool.noConfusion yes.2)]
        rfl
      rw [ite_eq_left rfl,ite_eq_left ⟨correct,rfl⟩]
      rfl
    rw [ite_eq_right correct,ite_eq_right (fun h => correct h.1)]
    rfl

def each (q : Probe) (limit : Nat) :=
  Flow.Linear.Plug.close Flow.Callback.Entry.heap (Flow.Callback.Entry.respond body)
    (Flow.Callback.Entry.invoke q (Dense.ops getter 17 (accepts q)) (Dense.request 16 17) limit)

theorem calls_iff {q limit h out t} :
    Runs machine (each q limit) ⟨h,[]⟩ out t ↔
    ∃ tr, Executes (Dense.ops getter 17 (accepts q)) h (Dense.request 16 17) tr ∧
      tr.events.length ≤ limit ∧ tr.result = out ∧ t = ⟨tr.heap,tr.events.reverse ++ []⟩ :=
  (Flow.Linear.Plug.closed Flow.Callback.Entry.heap (Flow.Callback.Entry.respond body)).trans
    (Flow.Callback.Entry.invoke_iff (implements q))

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
