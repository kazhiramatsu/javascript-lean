import FlowLinear
import Test262LiveEnv

/-!
Bindings retain their defining module. Reading an import follows its
owner each time. Assignment checks the original slot and never writes
through an indirect binding. A missing slot blocks this fragment, while
an uninitialized binding raises a ReferenceError in the current state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

abbrev Reply := ModuleLive.Completion
abbrev Code := Flow.Linear.Code Env

def store (loc : Location) (cell : Slot) : Code Unit :=
  .read fun s => .write (put s loc cell) (.done ())

def inspect {α : Type} (loc : Location) (k : Slot → Code α) : Code α :=
  .read fun s => fetch (slot loc s) k

def own (loc : Location) : Code Reply :=
  inspect loc fun
    | .direct _ none => .done (.raised .reference)
    | .direct _ (some v) => .done (.value v)
    | .indirect _ => .blocked "expected a direct binding"

def read (loc : Location) : Code Reply :=
  inspect loc fun
    | .direct .. => own loc
    | .indirect target => own target

def assign (loc : Location) (v : V) : Code Reply :=
  inspect loc fun
    | .direct _ none => .done (.raised .reference)
    | .direct true (some _) =>
      (store loc (.direct true (some v))).bind fun _ => .done (.value v)
    | .direct false (some _) | .indirect _ => .done (.raised .typeError)

def initializeSlot (loc : Location) (v : V) : Code Unit :=
  inspect loc fun
    | .direct mutable none => store loc (.direct mutable (some v))
    | _ => .blocked "binding cannot be initialized"

theorem own_eq (loc : Location) (s : Env) :
    effect (own loc) s = (ModuleLive.localRead s loc).map (fun v => (v,s)) := by
  unfold own inspect ModuleLive.localRead
  rw [effect]
  rcases slot loc s with _|⟨_,_|v⟩|⟨_⟩ <;> rfl

theorem read_eq (loc : Location) (s : Env) :
    effect (read loc) s = (ModuleLive.get s loc).map (fun v => (v,s)) := by
  unfold read inspect ModuleLive.get
  rw [effect]
  rcases slot loc s with _|⟨_,_⟩|⟨target⟩
  · rfl
  · exact own_eq loc s
  · exact own_eq target s

theorem assign_eq (loc : Location) (v : V) (s : Env) :
    effect (assign loc v) s = ModuleLive.setValue s loc v := by
  unfold assign inspect ModuleLive.setValue
  rw [effect]
  rcases slot loc s with _|⟨_|_,_|_⟩|⟨_⟩ <;> rfl

theorem initialize_eq (loc : Location) (v : V) (s : Env) :
    effect (initializeSlot loc v) s = (ModuleLive.initializeValue s loc v).map (Prod.mk ()) := by
  unfold initializeSlot inspect ModuleLive.initializeValue
  rw [effect]
  rcases slot loc s with _|⟨_,_|_⟩|⟨_⟩ <;> rfl

variable {s t : Env} {loc target : Location} {v previous : V} {reply : Reply}

theorem read_iff : Runs machine (read loc) s reply t ↔
    ModuleLive.get s loc = some reply ∧ s = t := by
  rw [Flow.Linear.runs_iff,read_eq]
  cases ModuleLive.get s loc with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  | some c =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; rfl

theorem assign_iff : Runs machine (assign loc v) s reply t ↔
    ModuleLive.setValue s loc v = some (reply,t) := by
  rw [Flow.Linear.runs_iff,assign_eq]

theorem initialize_iff : Runs machine (initializeSlot loc v) s () t ↔
    ModuleLive.initializeValue s loc v = some t := by
  rw [Flow.Linear.runs_iff,initialize_eq]
  cases ModuleLive.initializeValue s loc v with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some u => constructor <;> intro h <;> cases h <;> rfl

theorem live_change (link : slot loc s = some (.indirect target))
    (ready : slot target s = some (.direct true (some previous))) (next : V) :
    ∃ u, Runs machine (read loc) s (.value previous) s ∧
      Runs machine (assign target next) s (.value next) u ∧
      Runs machine (read loc) u (.value next) u ∧ slot loc u = some (.indirect target) := by
  obtain ⟨u,before,change,after,still⟩ := ModuleLive.live_change link ready next
  exact ⟨u,read_iff.mpr ⟨before,rfl⟩,assign_iff.mpr change,read_iff.mpr ⟨after,rfl⟩,still⟩

theorem initialize_import {w : Bool} (link : slot loc s = some (.indirect target))
    (waiting : slot target s = some (.direct w none)) (first other : V) :
    ∃ u, Runs machine (read loc) s (.raised .reference) s ∧
      Runs machine (initializeSlot target first) s () u ∧
      Runs machine (read loc) u (.value first) u ∧
      Runs machine (assign loc other) u (.raised .typeError) u ∧
      slot target u = some (.direct w (some first)) ∧ slot loc u = some (.indirect target) := by
  obtain ⟨u,before,init,current,still,after,deny⟩ :=
    ModuleLive.initialize_import link waiting first other
  exact ⟨u,read_iff.mpr ⟨before,rfl⟩,initialize_iff.mpr init,read_iff.mpr ⟨after,rfl⟩,
    assign_iff.mpr deny,current,still⟩

end JsProof.Test262.ModuleLiveComposition
