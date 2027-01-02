import JModelIteratorTrapFactory
import FlowClassLinearFallback

/-!
Capture a fresh trap by an inner proxy read. Carry the updated heap into the last-function test, and take the original invalid branch only on an unsupported capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph getKey bad route link label)
open IteratorInputs (context hooks)
open IteratorShape (ordinaryFunction)
open IteratorProxy (Trap Models)
variable {c : Observer} {g : Graph} {m : Method} {d : Values.Datum}
  {p : IteratorTrap.Program} {fixed : Bool} {call : Calls Cell}
open IteratorTrap (Captured)
open Flow.Linear (onBlocked resume_effect)

def capture (c : Observer) (handler : ObjectId) (k : Key) : Code Memory ObjectId :=
  insist (decide (handler = c.outer)) <|
    (obtainMethod c handler k).bind fun
      | .normal (.object fn) => .read fun h =>
        insist (decide (fn+1 = h.nodes.length)) (.done fn)
      | _ => .blocked "expected a fresh trap closure"

theorem captured : Ends (capture c handler k) h fn t ↔ Captured c h handler k fn t := by
  rw [capture,AsyncMachine.checked,decide_eq_true_iff,AsyncMachine.bind]
  constructor
  · rintro ⟨eq,out,u,read,last⟩
    cases out with
    | normal v =>
      cases v with
      | object id =>
        rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_iff,
          relation,Flow.Runs.done_iff] at last
        obtain ⟨fresh,rfl,rfl⟩ := last
        exact ⟨eq,obtained.mp read,fresh⟩
      | _ => cases relation.mp last
    | _ => cases relation.mp last
  · rintro ⟨eq,read,fresh⟩
    refine ⟨eq,_,_,obtained.mpr read,?_⟩
    rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_iff]
    exact ⟨fresh,relation.mpr .done⟩

theorem capture_eq (c : Observer) (handler : ObjectId) (k : Key) (h : Memory) :
    effect (capture c handler k) h = IteratorTrap.capture c h handler k := by
  rw [capture,Flow.Linear.test,IteratorTrap.capture]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,obtainMethod,request_eq (choose_iff c) (models c)]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object id =>
      dsimp only
      rw [effect,Flow.Linear.test]
      rfl
    | _ => rfl
  | _ => rfl

def lookup (c : Observer) (m : Proxies.Method) (handler : ObjectId) : Selection :=
  onBlocked ((capture c handler (key (label m))).bind fun fn => .done (.normal (some fn)))
    (emit bad)

theorem lookup_eq (c : Observer) (m : Proxies.Method) (handler : ObjectId) (h : Memory) :
    effect (lookup c m handler) h = some (IteratorTrap.lookup c h handler m) := by
  rw [lookup,onBlocked,effect,resume_effect,sequence,capture_eq,IteratorTrap.lookup]
  cases IteratorTrap.capture c h handler (key (label m)) with
  | none => rfl
  | some pair => cases pair; rfl

theorem select (g : Graph) : Selects (IteratorTrap.proxy g) (lookup g.relay .read) :=
  fun _ _ => lookup_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorTrapVM
