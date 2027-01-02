import JModelIteratorTrapRealm

/-!
The handler retrieves exactly the installed factory. Factory selection tests the data descriptor before the invocation allocates its fresh closure.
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
open FromClient (allocate)
open IteratorTrap (inner)

def choose (c : Observer) (handler : ObjectId) : Selection :=
  .read fun h => if decide (handler = c.handler) && decide (Proxies.Method.read = .read) &&
      decide (staticRead h handler getKey = some (.object c.factory)) then
    .done (.normal (some c.factory))
  else emit bad

theorem choose_iff (c : Observer) : Selects (inner c) (choose c) := by
  intro handler h
  change _ = some (IteratorTrap.selectFactory c h handler .read)
  rw [choose,effect,IteratorTrap.selectFactory]
  split <;> rfl

def factory (c : Observer) : Trap Cell := fun fn handler target _ self =>
  if decide (fn = c.factory) && decide (handler = c.handler) &&
     decide (target = c.dummy) && decide (self = .object c.outer) then
    (allocate ordinaryFunction).bind fun id => .done (.normal (.object id))
  else emit IteratorTrace.stuck

theorem models (c : Observer) : Models (inner c) (factory c) := by
  intro fn handler target k self h
  change _ = some (IteratorTrap.factory c h fn handler target k self)
  rw [factory,IteratorTrap.factory]
  split <;> rfl

theorem fresh_closure (hit : Ends (factory c fn handler target k self)
    h (.normal (.object i)) t) :
    fn = c.factory ∧ handler = c.handler ∧ target = c.dummy ∧ self = .object c.outer ∧
    h.allocate ordinaryFunction = (i,t) := by
  rw [relation,Flow.Linear.runs_iff,models c,Option.some.injEq] at hit
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := IteratorTrap.generated
    (c := c) (k := k) (h := h) (fn := fn) (handler := handler) (target := target)
    (receiver := self) hit
  change IteratorTrap.factory c h _ _ _ k _ = _ at hit
  rw [IteratorTrap.factory] at hit
  split at hit
  · cases hit; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · cases hit

def obtainMethod (c : Observer) (handler : ObjectId) (k : Key) : Get :=
  request (inner c) (choose c) (factory c) hooks.call handler k (.object handler)

theorem obtained {out : Objects.Completion V} :
    Ends (obtainMethod c handler k) h out t ↔
      Proxies.get (inner c) hooks.call h handler k (.object handler) = some (out,t) := by
  rw [relation,Flow.Linear.runs_iff,obtainMethod,request_eq (choose_iff c) (models c)]

end JsProof.JSCert.Registered.IteratorTrapVM
