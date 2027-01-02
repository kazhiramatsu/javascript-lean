import FlowClassBoxing

/-! A normal read or write under a handler that always throws
    cannot have called a getter or setter. The same normal result holds
    for every replacement handler, including stateful ones. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.NoAccessors
open Objects (Calls Heap Key ObjectId Value Get Read Write get_iff set_iff)
open Linear (machine)
variable {S : Type} {h t : Heap S} {i : ObjectId} {k : Key} {base v x : Objects.Value}
  {fuel : Nat} {d : Option Objects.Descriptor}

def forbid : Calls S := fun _ _ _ s => (.typeError,s)

theorem forbids : OrdinaryAccess.Dispatches machine (ObjectWrapper.reject (S := S)) forbid := by
  intro _ _ _
  exact Effect.Implements.done _

theorem pure_read (read : Read forbid h base d (.normal v,t)) (call : Calls S) :
    Read call h base d (.normal v,t) := by
  cases read with
  | absent => exact .absent
  | data => exact .data
  | missing => exact .missing

theorem unchanged (read : Read forbid h base d (.normal v,t)) : t = h := by
  cases read <;> rfl

theorem pure_write {b : Bool} (write : Write forbid h k x base d (.normal b,t)) (call : Calls S) :
    Write call h k x base d (.normal b,t) := by
  cases write with
  | absent done => exact .absent done
  | data done => exact .data done
  | readonly => exact .readonly
  | missing => exact .missing

theorem read_iff :
    Runs machine (OrdinaryAccess.get ObjectWrapper.reject i k base fuel) h (.normal v) t ↔
      ∀ call : Calls S, Get call h i k base fuel (.normal v,t) := by
  rw [OrdinaryAccess.get_iff forbids]
  dsimp only
  rw [← get_iff]
  exact ⟨fun ⟨hit,found,read⟩ call => ⟨hit,found,pure_read read call⟩,fun all => all forbid⟩

theorem write_iff {b : Bool} :
    Runs machine (OrdinaryAccess.set ObjectWrapper.reject i k x base fuel) h (.normal b) t ↔
      ∀ call : Calls S, Objects.Set call h i k x base fuel (.normal b,t) := by
  rw [OrdinaryAccess.set_iff forbids]
  dsimp only
  rw [← set_iff]
  exact ⟨fun ⟨hit,found,write⟩ call => ⟨hit,found,pure_write write call⟩,fun all => all forbid⟩

end JsProof.Flow.NoAccessors
