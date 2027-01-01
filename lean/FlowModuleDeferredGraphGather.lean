import FlowLinearIsolate
import FlowLinearWork
import Test262ModuleDeferredOrder

/-!
The initial traversal of a deferred edge stops at the first asynchronous
dependency. Each search sees all earlier names. Child edges are processed
before returning to the tail and retained names are deduplicated in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Graph := ModuleDeferredGraph.Program

def gather (p : Graph) : Nat → List String → List String → Code World (List String)
  | 0,_,_ => .blocked "incomplete dependency search"
  | _+1,_,[] => .done []
  | n+1,seen,x::xs =>
    .read fun w => fetch (ModuleDeferredGraph.search p w seen x) fun
      | .skip => gather p n (x::seen) xs
      | .retain => (gather p n (x::seen) xs).bind fun out => .done (x::out)
      | .descend more => gather p n (x::seen) (more ++ xs)

theorem gather_eq (p n seen todo w) : effect (gather p n seen todo) w =
    (ModuleDeferredGraph.gather p w n seen todo).map (fun out => (out,w)) := by
  induction n generalizing seen todo with
  | zero => rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons x xs =>
      rw [gather,effect,ModuleDeferredGraph.gather]
      rcases ModuleDeferredGraph.search p w seen x with _|_|_|⟨more⟩
      · rfl
      · exact ih _ _
      · dsimp only [fetch,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.sequence,ih]
        cases ModuleDeferredGraph.gather _ _ _ _ _ <;> rfl
      · exact ih _ _

def required (p : Graph) : Edge → Code World (List String)
  | .deferred x _ => gather p (Modules.loadBudget p.database) [] [x]
  | e => .done [e.request.name]

theorem required_eq (p e w) : effect (required p e) w =
    (ModuleDeferredGraph.required p w e).map (fun out => (out,w)) := by
  cases e with
  | deferred => exact gather_eq _ _ _ _ _
  | _ => rfl

def collect (p : Graph) : List Edge → List String → Code World (List String)
  | [],acc => .done acc
  | e::es,acc => (required p e).bind fun more =>
    collect p es (more.foldl ModuleDeferredGraph.pushUnique acc)

theorem collect_eq (p es acc w) : effect (collect p es acc) w =
    (ModuleDeferredGraph.collect p w es acc).map (fun out => (out,w)) := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih =>
    rw [collect,Flow.Linear.sequence,required_eq,ModuleDeferredGraph.collect]
    cases ModuleDeferredGraph.required p w e with
    | none => rfl
    | some => exact ih _

theorem retained {p : Graph} {x d} {w : World}
    (found : p.find x = some d) (fresh : w.finished.contains x = false)
    (awaits : d.body.async = true) (n) :
    Runs machine (gather p (n+2) [] [x]) w [x] w := by
  rw [Flow.Linear.runs_iff,gather_eq,ModuleDeferredGraph.first_async found fresh awaits]
  rfl

end JsProof.Test262.ModuleDeferredGraphComposition
