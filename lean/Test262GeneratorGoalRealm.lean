import Test262GeneratorGoalSyntax
import Test262AsyncFactoryObject
import Test262AsyncIntrinsic

/-!
Select the correct constructor in each of four separate intrinsic
graphs. The two generator worlds and the async function world have
different prototypes even where a graph-local identifier is reused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii World generatorBase generatorCtor functionCtor generatorProto)

def initial (k : Family) (mode : GeneratorMeta.Helpers) : World :=
  match k with
  | .async => AsyncFactory.initial mode
  | .asyncGenerator => AsyncMeta.initial mode
  | _ => {helpers := mode}

def Family.ctor : Family → ObjectId
  | .ordinary => functionCtor
  | .generator | .asyncGenerator => generatorCtor
  | .async => AsyncFactory.ctor

def literal (k : Family) (h : World) : ObjectId × World :=
  match k with
  | .ordinary => h.ordinary ""
  | .generator | .asyncGenerator => h.generator "" {}
  | .async => AsyncFactory.allocate h AsyncFactory.base "" 0

def discover (k : Family) (mode : GeneratorMeta.Helpers) (parent : Bool) := do
  let (f,h) := literal k (initial k mode)
  let (.object o) ← if parent then h.parent f else some (.object f) | none
  let (.object ctor) ← h.data o (key "constructor") | none
  guard (h.role ctor).callable
  return (ctor,h)

theorem inheritance (k : Family) (mode : GeneratorMeta.Helpers) (parent : Bool) :
    discover k mode parent = some (k.ctor,(literal k (initial k mode)).2) := by
  cases k <;> cases parent <;> rfl

def target (k : Family) :=
  match k with
  | .ordinary => some (functionCtor,initial k .plain)
  | _ => discover k .plain false

theorem reached (k : Family) :
    ∃ h, target k = some (k.ctor,h) ∧ (h.role k.ctor).callable = true := by
  cases k <;> exact ⟨_,rfl,rfl⟩

def generatorName := "GeneratorFunction"

def bind (helper : Bool) : Option World := do
  let (i,h) ← discover .generator (if helper then .ctor else .plain) (!helper)
  h.bind generatorName (.object i)

theorem ready (helper : Bool) :
    ∃ h, bind helper = some h ∧ h.read generatorName = some (.object generatorCtor) ∧
      (h.role generatorCtor).callable = true ∧ (h.role generatorCtor).constructible = true := by
  cases helper <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

def construct (t : World) : Option (Nat × World) := do
  let .object i ← t.read generatorName | none
  guard (i == generatorCtor && (t.role i).constructible)
  let .object p ← t.data i (key "prototype") | none
  guard (p == generatorBase)
  let (.object f,h) ← t.dynamic [] | none
  return (f,h)

def Constructor : Prop :=
  ∃ h t f u, bind true = some h ∧ h.read generatorName = some (.object generatorCtor) ∧
    AsyncIntrinsic.probe generatorName h = some (true,t) ∧
    construct t = some (f,u) ∧ AsyncIntrinsic.Result u f

theorem intrinsic : Constructor := by
  refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,_,rfl,by decide,rfl⟩

end JsProof.Test262.GeneratorGoal
