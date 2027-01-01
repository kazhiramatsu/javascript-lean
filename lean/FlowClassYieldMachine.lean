import FlowClassComputedFile
import Test262ComputedYieldFacts

/-!
The driver inspects each iteration result and resumes with no argument.
A method call inside the suspended computation uses the same class state.
No arbitrary external generator driver is assumed here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.YieldFlow
open Values Objects YieldKeys
open WithComputed (State Stage Item Assertion Subject)
open ComputedFlow (Queue ScriptStep)
open Flow (Runs)

inductive Request where
  | method (op : ClassFlow.Dispatch)
  | result (r : ResultValue)

inductive Reply where
  | method (r : ClassFlow.Reply)
  | next (value : Datum)
  | stop

abbrev Task := Flow.Plan State Request Reply
abbrev Outputs := List ResultValue

def part : Flow.Component State ClassFlow.Dispatch ClassFlow.Reply State Request Reply where
  view := id
  put := fun _ s => s
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .method
  pack := .method
  unpack := fun | .method x => some x | _ => none
  roundtrip := fun _ => rfl

def expand : Flow.Expansion State Request Reply
  | .method op => part.lift .method (ComputedFlow.expand op)
  | .result r => if continueLoop r then .done (.next .undef) else .done .stop

abbrev machine := Flow.plain expand

theorem fits : part.Fits ComputedFlow.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {α β : Type} {s t : State} {a : α} {b : β} {code : ScriptStep α} {out : Outputs}

def lifted (code : ScriptStep α) : Task α := part.lift id code

theorem lifted_iff : Runs machine (lifted code) s a t ↔ Runs ComputedFlow.machine code s a t := by
  rw [lifted,fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,rfl⟩ => run,fun run => ⟨_,_,run,rfl,rfl⟩⟩

theorem lifted_bind {k : α → Task β} :
    Runs machine ((lifted code).bind k) s b t ↔ ∃ v u,
      Runs ComputedFlow.machine code s v u ∧ Runs machine (k v) u b t := by
  rw [Runs.bind_iff]
  exact ⟨fun ⟨_,_,run,last⟩ => ⟨_,_,lifted_iff.mp run,last⟩,
    fun ⟨_,_,run,last⟩ => ⟨_,_,lifted_iff.mpr run,last⟩⟩

def offer (n : Nat) (rest : Task Outputs) : Task Outputs :=
  .request (.result (pause n)) fun
    | .next .undef => rest.bind fun tail => .done (pause n :: tail)
    | _ => .blocked "expected next with no argument"

def stop : Task Outputs :=
  .request (.result returned) fun
    | .stop => .done [returned]
    | _ => .blocked "driver did not stop"

theorem offer_iff {n : Nat} {rest : Task Outputs} :
    Runs machine (offer n rest) s out t ↔
      ∃ tail, Runs machine rest s tail t ∧ out = pause n :: tail := by
  rw [offer,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    cases run
    obtain ⟨tail,_,more,done⟩ := Runs.bind_iff.mp last
    cases done
    exact ⟨_,more,rfl⟩
  · rintro ⟨tail,more,rfl⟩
    exact ⟨trivial,.next .undef,s,.done,Runs.bind_iff.mpr ⟨tail,t,more,.done⟩⟩

theorem stop_iff : Runs machine stop s out t ↔ out = [returned] ∧ s = t := by
  rw [stop,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩; cases run; cases last; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨trivial,.stop,s,.done,.done⟩

end JsProof.Test262.Classes.YieldFlow
