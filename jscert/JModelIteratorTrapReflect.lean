import JModelIteratorTrapSelected

/-!
Validate the trap closure and receiver identities. Append the log entry before reading the target with the proxy as receiver.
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
open IteratorTrap (actual Reflected)
open IteratorAuditLog (record recorded record_iff)
open Flow.Linear (onBlocked resume_effect)

def reflect (g : Graph) : Trap Cell := fun fn handler target k receiver => .read fun h =>
  insist (decide (actual g h fn handler target receiver)) <|
    let args := (Reflection.Trap.arguments root target h (.read k receiver)).1
    (record g.relay.log "get" args).bind fun _ => IteratorConversion.get hooks target k receiver

theorem reflected : Ends (reflect g fn handler target k self) h answer.1 answer.2 ↔
    Reflected g h fn handler target k self answer := by
  rw [reflect,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,
    decide_eq_true_iff,AsyncMachine.bind]
  constructor
  · rintro ⟨ok,⟨⟩,t,pushed,read⟩
    rw [relation,Flow.Linear.runs_iff,IteratorConversion.get_eq] at read
    exact ⟨ok,_,t,rfl,recorded.mp pushed,Objects.get_iff.mpr read⟩
  · rintro ⟨ok,args,t,made,pushed,read⟩
    cases made
    exact ⟨ok,(),t,recorded.mpr pushed,
      Flow.Linear.trace_iff.mpr ((IteratorConversion.get_eq _ _ _ _ _).trans
        (Objects.get_iff.mp read))⟩

theorem reflect_iff : Ends (reflect g fn handler target k self) h answer.1 answer.2 ↔
    IteratorTrap.reflect g h fn handler target k self = some answer := by
  rw [reflected]
  refine ⟨?_,IteratorTrap.reflected⟩
  rintro ⟨ok,args,t,made,pushed,read⟩
  rw [IteratorTrap.reflect,decide_eq_true ok,made]
  dsimp only
  rw [record_iff.mp (recorded.mpr pushed)]
  exact Objects.get_iff.mp read

theorem reflect_eq (g : Graph) (fn handler target : ObjectId) (k : Key)
    (self : V) (h : Memory) :
    effect (reflect g fn handler target k self) h =
      IteratorTrap.reflect g h fn handler target k self := by
  apply Flow.Linear.effect_of_implements
  intro s r t
  exact relation.symm.trans (reflect_iff (answer := (r,t)))

def trap (g : Graph) : Trap Cell := fun fn handler target k receiver =>
  onBlocked (reflect g fn handler target k receiver) (emit IteratorTrace.stuck)

theorem model (g : Graph) : Models (IteratorTrap.proxy g) (trap g) := by
  intro fn handler target k self h
  change _ = some (IteratorTrap.read g h fn handler target k self)
  rw [trap,onBlocked,effect,resume_effect,reflect_eq,IteratorTrap.read]
  cases IteratorTrap.reflect g h fn handler target k self <;> rfl

end JsProof.JSCert.Registered.IteratorTrapVM
