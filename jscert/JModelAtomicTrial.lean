import JModelAtomicGate
import FlowSeries

/-!
Actually invoke the gate for each generated request. Type errors precede
all index effects. A range error keeps the complete coercion log.
The arbitrary external state can include memory and a waiting queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AtomicGate
open Test262 Test262.AtomicAccess
open Flow.Linear (Code)
open AsyncMachine (Ends)

abbrev World (S : Type) := List Hook × S
abbrev Index (S : Type) := AtomicAccess.Request (World S)
abbrev Tail (S A : Type) := Location → Code (World S) (Except Fault A)
variable {S A : Type} {s t : World S} {q : Trial} {op : AtomicAccess.Op}
  {seed : Index S} {k : Tail S A}

theorem built (ok : CheckedTrial q op) (seed : Index S) :
    ∃ req, q.request seed recordHooks = some req ∧
      ∀ s, access op q.receiver.target req s = (.error q.fault,recordHooks q.hooks s) := by
  have empty (s : World S) : recordHooks [] s = s := by
    rw [recordHooks,List.append_nil]
  obtain ⟨req,ready,blocked⟩ := ok.stops (A := Unit) seed recordHooks empty
  refine ⟨_,ready,?_⟩
  intro s
  have no := blocked (fun _ u => (.ok (),u)) s
  obtain ⟨result,t,eq⟩ : ∃ result t, access op q.receiver.target req s = (result,t) :=
    ⟨_,_,rfl⟩
  rw [invoke,eq] at no
  cases result with
  | ok => cases no
  | error f =>
    cases no
    exact eq

def invokeTrial (op : AtomicAccess.Op) (seed : Index S) (k : Tail S A) (q : Trial) :
    Code (World S) (Except Fault A) :=
  Flow.Linear.fetch (q.request seed recordHooks) fun req => perform op q.receiver.target req k

theorem stopped (ok : CheckedTrial q op) (seed : Index S) (k : Tail S A) (s : World S) :
    Ends (invokeTrial op seed k q) s (.error q.fault) (recordHooks q.hooks s) := by
  obtain ⟨req,got,accessed⟩ := built ok seed
  rw [invokeTrial,got]
  exact halts (accessed s) k

def assertion (op : AtomicAccess.Op) (seed : Index S) (k : Tail S A) (q : Trial) :
    Code (World S) Unit :=
  Flow.Linear.insist (q.allowed op) <| (invokeTrial op seed k q).bind fun
    | .ok _ => .blocked "unexpected memory access"
    | .error e => Flow.Linear.insist (decide (e = q.fault)) (.done ())

theorem assertion_iff :
    Ends (assertion op seed k q) s () t ↔ CheckedTrial q op ∧ recordHooks q.hooks s = t := by
  rw [assertion,AsyncMachine.checked,allowed_iff]
  refine and_congr_right fun valid => ?_
  have exactRun := stopped valid seed k s
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨result,v,run,done⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique exactRun run
    exact (Flow.Runs.done_iff.mp (AsyncMachine.relation.mp
      (AsyncMachine.checked.mp done).2)).2
  · rintro rfl
    exact ⟨_,_,exactRun,AsyncMachine.checked.mpr
      ⟨decide_eq_true rfl,AsyncMachine.relation.mpr .done⟩⟩

end JsProof.JSCert.Registered.AtomicGate
