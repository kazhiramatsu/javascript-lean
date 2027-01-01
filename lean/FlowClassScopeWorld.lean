import FlowClassScopeLayout
import FlowClassScopeRead

/-!
Initialization and private calls share one world and disjoint request
routes. Lifting a private operation changes only the heap. Lifting a
class installation can also extend the closure tables, never templates.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

inductive Route where
  | building (q : ClassFlow.Dispatch)
  | calling (functions : Functions) (q : ClassFlow.Dispatch)

abbrev WorldStep := Flow.Plan World Route ClassFlow.Reply

def setupPart : Flow.Component State ClassFlow.Dispatch ClassFlow.Reply
    World Route ClassFlow.Reply where
  view := World.state
  put := fun w s => {w with state := s}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .building
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def privatePart (fs : Functions) : Flow.Component Store ClassFlow.Dispatch ClassFlow.Reply
    World Route ClassFlow.Reply where
  view := fun w => w.state.heap
  put := World.withHeap
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := Route.calling fs
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def expand : Flow.Expansion World Route ClassFlow.Reply
  | .building q => setupPart.lift id (initExpand q)
  | .calling fs q => (privatePart fs).lift id (expandSlots fs q)

abbrev machine := Flow.plain expand

theorem setup_fits : setupPart.Fits initMachine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem private_fits (fs : Functions) : (privatePart fs).Fits (slots fs) machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {α β : Type} {w t : World} {a : α} {b : β}

def building (code : InitStep α) : WorldStep α := setupPart.lift id code

def scope (code : State → ProgramStep α) : WorldStep α :=
  .read fun w => (privatePart w.state.functions).lift id (code w.state)

theorem building_iff {code : InitStep α} :
    Runs machine (building code) w a t ↔
      ∃ s, Runs initMachine code w.state a s ∧ {w with state := s} = t := by
  rw [building,setup_fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,same⟩ => ⟨_,run,same⟩,fun ⟨_,run,same⟩ => ⟨_,_,run,rfl,same⟩⟩

theorem scope_iff {code : State → ProgramStep α} :
    Runs machine (scope code) w a t ↔
      ∃ h, Runs (slots w.state.functions) (code w.state) w.state.heap a h ∧ w.withHeap h = t := by
  rw [scope,Runs.read_iff,(private_fits _).iff]
  exact ⟨fun ⟨_,_,run,rfl,same⟩ => ⟨_,run,same⟩,fun ⟨_,run,same⟩ => ⟨_,_,run,rfl,same⟩⟩

def startLayout (outer : List Scope) (entries : List Entry) : WorldStep Plan :=
  building (beginClass outer entries)

theorem begin_bind {outer : List Scope} {entries : List Entry} {k : Plan → WorldStep β} :
    Runs machine ((startLayout outer entries).bind k) w b t ↔
      ∃ p s, plan w.state outer entries = some (p,s) ∧ Runs machine (k p) {w with state := s} b t := by
  rw [startLayout,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,first,last⟩
    obtain ⟨s,ran,rfl⟩ := building_iff.mp first
    exact ⟨p,s,begin_class.mp ran,last⟩
  · rintro ⟨p,s,ran,last⟩
    exact ⟨_,_,building_iff.mpr ⟨_,begin_class.mpr ran,rfl⟩,last⟩

def side (side : Side) (owner r : ObjectId) : WorldStep Unit :=
  building (initializeSide side owner r)

theorem side_bind {part : Side} {owner r : ObjectId} {k : Unit → WorldStep β} :
    Runs machine ((side part owner r).bind k) w b t ↔
      ∃ s, part.run owner r w.state = some s ∧ Runs machine (k ()) {w with state := s} b t := by
  rw [side,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨s,ran,rfl⟩ := building_iff.mp first
    exact ⟨s,initialize_side.mp ran,last⟩
  · rintro ⟨s,ran,last⟩
    exact ⟨_,_,building_iff.mpr ⟨_,initialize_side.mpr ran,rfl⟩,last⟩

end JsProof.Test262.Classes.ScopeFlow
