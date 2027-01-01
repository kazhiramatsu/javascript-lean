import FlowClassFreshCommand
import Test262ClassFactoryHandle

/-!
Keep realm origins and handle identities separate from ordinary class state.
Project every Fresh step, including a nested accessor request, into this world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

abbrev Task := Flow.Plan World FreshFlow.Route FreshFlow.Reply

def part : Flow.Component Fresh.World FreshFlow.Route FreshFlow.Reply
    World FreshFlow.Route FreshFlow.Reply where
  view := World.state
  put := fun w s => {w with state := s}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := id
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def expand : Flow.Expansion World FreshFlow.Route FreshFlow.Reply :=
  fun op => part.lift id (FreshFlow.expand op)

abbrev machine := Flow.plain expand

theorem fits : part.Fits FreshFlow.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {α β : Type} {s t : World} {a : α} {b : β} {code : FreshFlow.Task α}

def sub (code : FreshFlow.Task α) : Task α := part.lift id code

theorem sub_iff :
    Runs machine (sub code) s a t ↔ ∃ w,
      Runs FreshFlow.machine code s.state a w ∧ {s with state := w} = t := by
  rw [sub,fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,eq⟩ => ⟨_,run,eq⟩,fun ⟨_,run,eq⟩ => ⟨_,_,run,rfl,eq⟩⟩

theorem sub_bind {k : α → Task β} :
    Runs machine ((sub code).bind k) s b t ↔ ∃ v w,
      Runs FreshFlow.machine code s.state v w ∧
      Runs machine (k v) {s with state := w} b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨_,run,rfl⟩ := sub_iff.mp start
    exact ⟨_,_,run,last⟩
  · rintro ⟨_,_,run,last⟩; exact ⟨_,_,sub_iff.mpr ⟨_,run,rfl⟩,last⟩

def fetch (f : World → Option α) (k : α → Task β) : Task β :=
  .read fun w =>
    match f w with
    | some v => k v
    | none => .blocked "missing realm binding"

theorem fetch_iff {f : World → Option α} {k : α → Task β} :
    Runs machine (fetch f k) s b t ↔ ∃ v, f s = some v ∧ Runs machine (k v) s b t := by
  rw [fetch,Runs.read_iff]
  cases f s with
  | none => exact ⟨fun q => (by cases q),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some v => exact ⟨fun ran => ⟨v,rfl,ran⟩,fun ⟨_,eq,ran⟩ => by cases eq; exact ran⟩

end JsProof.Test262.Classes.FactoryFlow
