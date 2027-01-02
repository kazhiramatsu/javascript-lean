import JModelAtomicGate
import Test262AtomicWaitReceiver
import FlowSeries

/-!
An index that would throw Test262Error distinguishes an invalid receiver
from an error in the index or the subsequent memory operation. A genuine
early TypeError then works with every index, including a mutating one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.WaitReceiver
open Test262 Test262.AtomicWaitReceiver
open AtomicAccess (Location Fault Request)
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {S A : Type} {s t : S} {p : Probe} {ctx : Context}

abbrev Next (S A : Type) := Probe → Location → Code S (Except Fault A)

def catchType : Except Fault A → Code S Unit
  | .error .typeError => .done ()
  | _ => .blocked "expected a TypeError before index coercion"

def trial (ctx : Context) (req : Probe → Request S) (k : Next S A) (p : Probe) : Code S Unit :=
  Flow.Linear.insist (p.valid ctx) <|
    (AsyncMachine.observe fun _ => p.receiver.resolve ctx p.fresh).bind fun actual =>
      (AtomicGate.perform p.op actual.target (req p) (k p)).bind catchType

theorem abort (ok : p.Denied ctx) (req : Probe → Request S) (k : Next S A) (s : S) :
    Ends (trial ctx req k p) s () s := by
  obtain ⟨actual,resolved,why⟩ := ok.target
  have bad := (reason_iff _ ok.waitable _).mpr why
  exact AsyncMachine.checked.mpr ⟨ok.correct,AsyncMachine.bind.mpr
    ⟨_,_,AsyncMachine.observe_iff.mpr ⟨resolved,rfl⟩,AsyncMachine.bind.mpr
      ⟨_,_,AtomicGate.halts (AtomicAccess.before_index bad (req p) s) (k p),
        AsyncMachine.relation.mpr .done⟩⟩⟩

def poisoned : Probe → Request S := fun _ s => (.error .test262Error,s)
def blocked : Next S Unit := fun _ _ => .blocked "unexpected memory access"

theorem distinguishes :
    Ends (trial ctx poisoned blocked p) s () t ↔ p.Denied ctx ∧ s = t := by
  constructor
  · intro run
    obtain ⟨valid,checked⟩ := AsyncMachine.checked.mp run
    obtain ⟨actual,before,read,rest⟩ := AsyncMachine.bind.mp checked
    obtain ⟨resolved,rfl⟩ := AsyncMachine.observe_iff.mp read
    have wait := Probe.valid_op valid
    cases v : AtomicAccess.validate p.op actual.target with
    | none =>
      have denied : p.Denied ctx := ⟨valid,wait,actual,resolved,(reason_iff _ wait _).mp v⟩
      exact ⟨denied,(AsyncMachine.unique (abort denied poisoned blocked s) run).2⟩
    | some checked =>
      obtain ⟨out,u,hit,tail⟩ := AsyncMachine.bind.mp rest
      have fail := AtomicAccess.index_throw (request := poisoned p) (s := s) v
        (show poisoned p s = (.error .test262Error,s) from rfl)
      obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (AtomicGate.halts fail (blocked p)) hit
      cases AsyncMachine.relation.mp tail
  · rintro ⟨ok,rfl⟩
    exact abort ok ..

end JsProof.JSCert.Registered.WaitReceiver
