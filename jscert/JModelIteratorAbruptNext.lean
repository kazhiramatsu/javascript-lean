import JModelIteratorAbruptRealm

/-!
The only call accepted by the protocol is the captured next method with its receiver and no arguments. Recover that invocation from a successful advance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
def next (spec : Trap) : V → Code Memory ObjectId
  | .object fn => insist (decide (fn = userNext)) (result spec.done)
  | _ => .blocked "expected next"

def advance (i : ObjectId) (spec : Trap) (r : Record) : Code Memory ObjectId :=
  insist (decide (r.iterator = i)) (next spec r.method)

theorem advance_iff :
    Ends (advance i spec r) h j t ↔
      Iteration.advance (ops i spec) h r.iterator r.method = (.ok j,t) := by
  rw [advance,AsyncMachine.checked,decide_eq_true_iff]
  constructor
  · rintro ⟨same,good⟩
    cases method : r.method with
    | object fn =>
      rw [method,next,AsyncMachine.checked,decide_eq_true_iff] at good
      obtain ⟨rfl,made⟩ := good
      rw [relation,Flow.Linear.runs_iff,result_eq,Option.some.injEq] at made
      have ok : (ops i spec).call userNext (.object i) [] h =
          (.normal (.object j),t) := by
        change IteratorProxyValue.call i spec userNext (.object i) [] h = _
        rw [IteratorProxyValue.call,decide_eq_true (show Objects.Value.object i = .object i from rfl),
          made]
        rfl
      have known : (ops i spec).callable h userNext = true := rfl
      rw [Iteration.advance,same,Keyed.Constructor.call,ite_eq_left known,ok]
    | _ => rw [method] at good; cases relation.mp good
  · intro hit
    rw [Iteration.advance] at hit
    cases method : r.method with
    | object fn =>
      rw [method,Keyed.Constructor.call] at hit
      cases ready : (ops i spec).callable h fn with
      | false => rw [ready] at hit; cases hit
      | true =>
        rw [ite_eq_left ready] at hit
        cases sent : (ops i spec).call fn (.object r.iterator) [] h with
        | mk exit u =>
          rw [sent] at hit
          cases exit with
          | normal v =>
            cases v with
            | object id =>
              cases hit
              obtain ⟨rfl,same,_,made⟩ := IteratorProxyValue.advanced sent
              exact ⟨Objects.Value.object.inj same,
                AsyncMachine.checked.mpr ⟨rfl,Flow.Linear.trace_iff.mpr (congrArg some made)⟩⟩
            | _ => cases hit
          | _ => cases hit
    | _ => rw [method] at hit; cases hit

theorem quiet (i : ObjectId) (spec : Trap) : Plain (ops i spec).call := by
  intro fn id v h hit
  change IteratorProxyValue.call i spec fn (.object id) [] h = _ at hit
  rw [IteratorProxyValue.call] at hit
  split at hit
  · cases allocated : IteratorProxyValue.allocate h spec.done with
    | mk j t =>
      rw [allocated] at hit
      cases hit
      have bigger := (fresh (Flow.Linear.trace_iff.mpr (congrArg some allocated))).2.2.2.2
      exact False.elim (Nat.ne_of_lt (Nat.lt_add_of_pos_right (show 0 < 4 from by decide)) bigger)
  · cases hit

end JsProof.JSCert.Registered.IteratorValueFailure
