import FlowClassFreshDispatch
import FlowClassLayout
import FlowComponent

/-!
A Flow component shares the heap with the class world. Installing fields
and running accessor or method bodies preserve the public closure table,
lexical environments and local bindings. Public calls use a separate
route because they may allocate another class and return an object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

inductive Route where
  | install (op : ClassFlow.Dispatch)
  | privateCall (fs : Functions) (op : ClassFlow.Dispatch)
  | publicCall (fn : Closure) (r : ObjectId) (args : List V)

inductive Reply where
  | scalar (v : ClassFlow.Reply)
  | result (v : Objects.Completion V)

abbrev Task := Flow.Plan World Route Reply
abbrev Handler := Closure → ObjectId → List V → Task (Objects.Completion V)

def part (send : ClassFlow.Dispatch → Route) :
    Flow.Component Store ClassFlow.Dispatch ClassFlow.Reply World Route Reply where
  view := World.heap
  put := fun w h => {w with heap := h}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := send
  pack := .scalar
  unpack := fun
    | .scalar d => some d
    | _ => none
  roundtrip := fun _ => rfl

def expandUsing (enter : Handler) : Flow.Expansion World Route Reply
  | .install op => (part .install).lift .scalar (ClassFlow.expand op)
  | .privateCall fs op => (part (.privateCall fs)).lift .scalar (expandSlots fs op)
  | .publicCall fn receiver args =>
    (enter fn receiver args).bind fun result => .done (.result result)

abbrev system (enter : Handler) := Flow.plain (expandUsing enter)

variable {α β : Type} {enter : Handler} {s t : World} {a : α} {b : β}

theorem setup_fits :
    (part .install).Fits ClassFlow.machine (system enter) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem slot_fits (fs : Functions) :
    (part (.privateCall fs)).Fits (slots fs) (system enter) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def setup (code : ProgramStep α) : Task α := (part .install).lift id code

def scopedCall (code : ProgramStep α) : Task α :=
  .read fun w => (part (.privateCall w.functions)).lift id code

theorem setup_iff {code : ProgramStep α} :
    Runs (system enter) (setup code) s a t ↔
      ∃ h, Runs ClassFlow.machine code s.heap a h ∧ {s with heap := h} = t := by
  rw [setup,(setup_fits (enter := enter)).iff]
  exact ⟨fun ⟨_,_,run,rfl,eq⟩ => ⟨_,run,eq⟩,fun ⟨_,run,eq⟩ => ⟨_,_,run,rfl,eq⟩⟩

theorem setup_bind {code : ProgramStep α} {k : α → Task β} :
    Runs (system enter) ((setup code).bind k) s b t ↔ ∃ a h,
      Runs ClassFlow.machine code s.heap a h ∧
      Runs (system enter) (k a) {s with heap := h} b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨_,run,rfl⟩ := setup_iff.mp start
    exact ⟨_,_,run,last⟩
  · rintro ⟨_,_,run,last⟩; exact ⟨_,_,setup_iff.mpr ⟨_,run,rfl⟩,last⟩

theorem scoped_iff {code : ProgramStep α} :
    Runs (system enter) (scopedCall code) s a t ↔ ∃ h,
      Runs (slots s.functions) code s.heap a h ∧ {s with heap := h} = t := by
  rw [scopedCall,Runs.read_iff,(slot_fits (enter := enter) _).iff]
  exact ⟨fun ⟨_,_,run,rfl,eq⟩ => ⟨_,run,eq⟩,fun ⟨_,run,eq⟩ => ⟨_,_,run,rfl,eq⟩⟩

def choose (input : Option α) (k : α → Task β) : Task β :=
  match input with
  | some v => k v
  | none => .blocked "missing class input"

theorem choose_iff {input : Option α} {k : α → Task β} :
    Runs (system enter) (choose input k) s b t ↔
      ∃ a, input = some a ∧ Runs (system enter) (k a) s b t := by
  cases input with
  | none => exact ⟨fun q => (by cases q),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some v => exact ⟨fun ran => ⟨v,rfl,ran⟩,fun ⟨_,eq,ran⟩ => by cases eq; exact ran⟩

def fetch (f : World → Option α) (k : α → Task β) : Task β :=
  .read fun w => choose (f w) k

theorem fetch_iff {f : World → Option α} {k : α → Task β} :
    Runs (system enter) (fetch f k) s b t ↔
      ∃ a, f s = some a ∧ Runs (system enter) (k a) s b t :=
  Runs.read_iff.trans choose_iff

theorem then_iff {x : Task α} {k : α → Task β}
    {f : Flow.Effect.Step World α} {g : α → Flow.Effect.Step World β}
    (first : Implements (system enter) x f)
    (rest : ∀ a, Implements (system enter) (k a) (g a)) :
    Implements (system enter) (x.bind k)
      (fun w => do let (v,u) ← f w; g v u) := by
  intro w result t
  rw [Implements.bind first rest,Flow.Effect.sequence]
  dsimp only
  cases f w <;> rfl

end JsProof.Test262.Classes.FreshFlow
