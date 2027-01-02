import JModelIteratorTrapOccurrence
import JModelIteratorProxyValidation

/-!
Read and identify the requested method before validating its primitive argument. A failed callback check performs the return lookup immediately.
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
open IteratorProxyGate (enter enter_eq enter_iff)
open IteratorTrap (proxy functionMethod Observed)
open IteratorTrace (required)
open Assignment.Closing (returnKey)
open Iteration.ProxyGuard (read)

theorem reads (g : Graph) : IteratorProxyGate.Reads (proxy g) context g.proxy (access g) :=
  fun _ _ => request_eq (select g) (model g) _ _ _ _ _

def Invoked (g : Graph) (h : Memory) (m : Method) (d : Values.Datum) (z : Memory) :=
  ∃ t, Ends (access g (key m.label)) h (.normal (.object m.id)) t ∧
    required m = .function ∧
    Ends (IteratorProxyGate.enter context g.proxy (access g) .fixed .function (.primitive d)) t .typeError z ∧
    (data z).invalid = false

theorem observed : Invoked g h m d z ↔ Observed g h m d z := by
  constructor
  · rintro ⟨t,read,requiredTag,called,clean⟩
    have entered := (enter_iff (reads g)).mp called
    obtain ⟨got,opened,eq⟩ := (Iteration.ProxyGuard.invalid_iff
      (show context.callable t (.primitive d) = false from rfl)).mp
        (Iteration.ProxyGuard.enter_iff.mpr entered)
    exact ⟨t,got,(access_iff (answer := (.normal (.object m.id),t))).mp read,
      requiredTag,entered,opened,congrArg Prod.snd eq,clean⟩
  · rintro ⟨t,got,read,requiredTag,entered,_,_,clean⟩
    exact ⟨t,access_iff.mpr read,requiredTag,(enter_iff (reads g)).mpr entered,clean⟩

theorem run_iff : Invoked g h m d z ↔ IteratorTrap.run g h m d = some z := by
  refine ⟨?_,fun ran => observed.mpr (IteratorTrap.observed ran)⟩
  rintro ⟨t,read,requiredTag,called,clean⟩
  have hit := (access_iff (answer := (.normal (.object m.id),t))).mp read
  rw [relation,Flow.Linear.runs_iff,enter_eq (reads g)] at called
  rw [IteratorTrap.run,hit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  have method : functionMethod m = true := by rw [functionMethod,requiredTag]
  rw [decide_eq_true rfl,method,show (guard ((true && true) = true) : Option Unit) = some () from rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [called]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [clean]
  rfl

end JsProof.JSCert.Registered.IteratorTrapVM
