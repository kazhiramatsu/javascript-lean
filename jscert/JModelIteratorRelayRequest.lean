import JModelIteratorRelayAcquire

/-!
next reuses the captured method. return performs a fresh read, dispatches the result, and allocates a completed result for a missing method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (ops access)
open Iteration (Record)

def finish (s : IteratorRelay.State) : Objects.Completion V → Action
  | .normal (.primitive .null) | .normal (.primitive .undef) => IteratorWrapper.finish root (.normal none)
  | .normal method => dispatch s method
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem finish_eq (s : IteratorRelay.State) (i : ObjectId) (r : Objects.Completion V) (h : Memory) :
    effect (finish s r) h = some (Iteration.From.afterReturn (ops s) root i (r,h)) := by
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      change effect (dispatch s (.object fn)) h = _
      rw [dispatch_eq s i]
      dsimp only [Iteration.From.afterReturn,Assignment.Closing.invoke,Keyed.Constructor.call]
      cases (ops s).callable h fn with
      | false => rfl
      | true =>
        cases (ops s).call fn (.object i) [] h with
        | mk r t => cases r <;> rfl
    | primitive d =>
      cases d with
      | null | undef => exact IteratorWrapper.finish_eq root (.normal none) h
      | _ => rfl
    | symbol => rfl
  | _ => rfl

def request (s : IteratorRelay.State) : Option Record → Request → Action
  | none,_ => .done .typeError
  | some r,.next => dispatch s r.method
  | some r,.leave => (read s r.iterator returnKey).bind (finish s)

theorem request_eq (s : IteratorRelay.State) (slot : Option Record) (q : Request) (h : Memory) :
    effect (request s slot q) h = Iteration.ProxyFrom.request (access s) (ops s) root h slot q := by
  cases slot with
  | none => cases q <;> rfl
  | some r =>
    cases q with
    | next => exact dispatch_eq s r.iterator r.method h
    | leave =>
      rw [request,sequence,read_eq]
      dsimp only [Iteration.ProxyFrom.request,access]
      apply continue_eq
      rintro ⟨got,u⟩
      exact finish_eq s r.iterator got u

theorem live {r : Record} {out : Objects.Completion V} :
    Ends (request s (some r) .leave) h out t ↔
      ∃ got u, Ends (read s r.iterator returnKey) h got u ∧ Ends (finish s got) u out t :=
  AsyncMachine.bind

theorem cached {r : Record} :
    Ends (request s (some r) .next) h answer.1 answer.2 ↔
      Keyed.Constructor.call (ops s) h r.iterator [] r.method = answer := by
  rw [relation,Flow.Linear.runs_iff,request,dispatch_eq s r.iterator,Option.some.injEq]

end JsProof.JSCert.Registered.IteratorForwarding
