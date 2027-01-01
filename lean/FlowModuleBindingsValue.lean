import FlowModuleLocals
import Test262ModuleBindingsNames

/-!
Scalar reads and typeof split at unresolvable names. A lexical binding in
the temporal dead zone is resolvable. Both paths retain that distinction
through the shared core module read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleBindingsComposition
open ModuleBindings (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleLive (Location)
abbrev Code := Flow.Linear.Code World

def locals : Flow.Linear.Projection ModuleLive.Env World :=
  Flow.Linear.projection World.env (fun s t => {s with env := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def value (k : Location) : Code ModuleLive.Completion :=
  .read fun s =>
    if s.missing k then .done (.raised .reference)
    else insist (s.scalar k) (ModuleLocals.read locals k)

def typeOf (k : Location) : Code ModuleLive.Completion :=
  .read fun s =>
    if s.missing k then .done (.value (ModuleLive.string "undefined"))
    else (value k).bind fun
      | .raised e => .done (.raised e)
      | .value v => .done (.value (ModuleLive.string v.typeName))

theorem value_eq (k : Location) (s : World) :
    effect (value k) s = (ModuleBindings.value s k).map (fun v => (v,s)) := by
  rw [value,effect,ModuleBindings.value]
  cases s.missing k with
  | true => rfl
  | false =>
    cases s.scalar k with
    | false => rfl
    | true => exact ModuleLocals.read_eq locals k s

theorem typeOf_eq (k : Location) (s : World) :
    effect (typeOf k) s = (ModuleBindings.typeOf s k).map (fun v => (v,s)) := by
  rw [typeOf,effect,ModuleBindings.typeOf]
  cases s.missing k with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide),Flow.Linear.sequence,value_eq]
    rcases ModuleBindings.value s k with _|(_|_) <;> rfl

variable {s : World} {k target : Location}

theorem unresolvable (h : s.missing k = true) :
    Runs machine (value k) s (.raised .reference) s ∧
    Runs machine (typeOf k) s (.value (ModuleLive.string "undefined")) s := by
  obtain ⟨v,t⟩ := ModuleBindings.unresolvable h
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,value_eq,typeOf_eq,v,t]
  exact ⟨rfl,rfl⟩

theorem lexical_dead_zone {w : Bool}
    (origin : ModuleLive.slot k s.env = some (.indirect target))
    (cell : ModuleLive.slot target s.env = some (.direct w none))
    (data : ModuleBindings.contents target s.arrays = none) :
    Runs machine (typeOf k) s (.raised .reference) s := by
  rw [Flow.Linear.runs_iff,typeOf_eq,ModuleBindings.lexical_dead_zone origin cell data]
  rfl

end JsProof.Test262.ModuleBindingsComposition
