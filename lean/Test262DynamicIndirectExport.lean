import Test262DynamicReuseRead
import Test262ModuleEffects

/-!
ES2025 §8.2.3 and §16.2.3. An expression export uses the initially uninitialized mutable internal name *default*. The language exposes no assignment syntax for it. Initialize it to the new import promise itself before its resolution. The namespace reads that slot without waiting for the nested module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open Values
open DynamicActive (Batch)
open ModuleLive
open Objects.Assign (bind_some_iff)

structure Export where
  name : String
  nested : Text
  deriving Repr

def key (owner : String) : Location := ⟨owner,"*default*"⟩

-- The expression is evaluated separately by perform. The projection
-- supplies the binding shape for linking and instantiation only.
def Export.project (x : Export) : UnitSource :=
  ⟨x.name,[.declaration "*default*" (.lexical false (.literal .undef)),
    .publish "*default*" "default"]⟩

def Export.db (x : Export) := database [x.project]

-- ModuleLive's value domain excludes native promises. Extend its store
-- with one typed overlay, keyed by the initialized location. No sentinel
-- value represents a promise and no other cell can change.
structure Extended where
  base : Env
  overlay : Option (Location × Nat)
  calls : Batch
  deriving Repr

inductive Binding where
  | regular (slot : Slot)
  | promise (id : Nat)
  deriving Repr, DecidableEq

def Extended.cell (s : Extended) (k : Location) : Option Binding :=
  match s.overlay with
  | some (address,id) =>
    if k = address then some (.promise id) else Binding.regular <$> slot k s.base
  | none => Binding.regular <$> slot k s.base

def Extended.read (s : Extended) (x : Export) : Option Binding := do
  let .found location ← ModuleLive.lookup x.db x.name "default" | none
  s.cell location

def start (root : Text) (env : Env) : Extended :=
  ⟨env,none,(DynamicActive.submit (.literal root) {}).2⟩

def finish (root : Text) (x : Export) (env : Env) : Extended :=
  ⟨env,some (key x.name,1),DynamicReuse.last ⟨root,x.nested⟩ {}⟩

def bindDefault (owner : String) (s : Extended) (id : Nat) : Option Extended := do
  let some (.regular (.direct true none)) := s.cell (key owner) | none
  guard s.overlay.isNone
  return {s with overlay := some (key owner,id)}

def perform (owner : String) (s : Extended) (path : Text) : Option Extended := do
  let (id,t) ← DynamicActive.capability (.literal path) DynamicReuse.ordinary s.calls
  bindDefault owner {s with calls := t} id

def model (root : Text) : ModuleEffects.Model Export Text Extended :=
  ⟨Export.project,fun x => [x.nested],start root,fun _ => perform⟩

def execute (root : Text) (x : Export) :=
  ModuleEffects.complete (model root) [x] x.name

theorem began (env : Env) (root : Text) :
    DynamicActive.capability (.literal root) DynamicReuse.ordinary {} = some (0,(start root env).calls) :=
  DynamicActive.dispatched _ _ _

theorem reached {root x env s}
    (h : perform (Export.name x) (start root env) x.nested = some s) :
    (start root env).cell (key x.name) = some (.regular (.direct true none)) ∧
      s = finish root x env := by
  unfold perform at h
  rw [DynamicActive.dispatched] at h
  let t := DynamicReuse.last ⟨root,x.nested⟩ {}
  change bindDefault x.name ⟨env,none,t⟩ 1 = some s at h
  unfold bindDefault at h
  split at h
  · next cell => cases h; exact ⟨cell,rfl⟩
  · cases h

theorem finish_cell (root x env) :
    (finish root x env).cell (key x.name) = some (.promise 1) := by
  change (if key x.name = key x.name then _ else _) = _
  rw [ite_eq_left rfl]

theorem other_cell {root x env k} (different : k ≠ key x.name) :
    (finish root x env).cell k = (start root env).cell k := by
  unfold Extended.cell
  dsimp only [finish,start]
  rw [ite_eq_right different]

theorem once (root x env) (owner : String) (id : Nat) :
    bindDefault owner (finish root x env) id = none := by
  unfold bindDefault
  split <;> rfl

end JsProof.Test262.DynamicIndirect
