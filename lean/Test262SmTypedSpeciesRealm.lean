import Test262TypedSpeciesDefaultCreate

/-!
Constructor assignment traverses the prototype property before installing an own field. A direct intrinsic has an inherited @@species getter, whereas a holder supplies a data property. Keep their traces distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (Arguments Produced big)
open ByteConversions (Column atIndex)
open TypedSpecies (Memory Changed call selection symbol customId sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open SpeciesConstructor (Selected ctorKey)

inductive Binding where
  | chosen (boxed same : Bool)
  | absent | math | empty | nullish
  | bad (boxed : Bool) (message : Text)
  deriving Lean.ToExpr

def intrinsic (same : Bool) := if same then 2 else customId

def Binding.box : Binding → Option V
  | .chosen true same => some (.object (intrinsic same))
  | .empty => some .undef
  | .nullish => some (.primitive .null)
  | .bad true msg => some (.primitive (.text msg))
  | _ => none

def Binding.value : Binding → V
  | .chosen false same => .object (intrinsic same)
  | .absent => .undef
  | .math => .object 9
  | .bad false msg => .primitive (.text msg)
  | _ => .object 3

def Binding.alternate : Binding → Bool
  | .chosen _ false => true
  | _ => false

def Binding.ctor (b : Binding) := if b.alternate then customId else 2
def Binding.proto (b : Binding) := if b.alternate then 16 else 1

def Binding.choice : Binding → Objects.Completion Nat
  | .bad .. => .typeError
  | b => .normal b.ctor

def classNode (p : Nat) : Objects.Object :=
  {prototype:=some 14,properties:=[(key "prototype",.data (.object p) false false false)]}

def realm : Memory :=
  let h := (TypedSpecies.initial.setNode 2 (classNode 1)).setNode customId (classNode 16)
  let t := h.setNode 16 {properties:=[(ctorKey,.data (.object customId) true false true)]}
  let t := t.setNode 4 {properties:=[(key "sin",.data (.object 9) true false true)]}
  let t := t.setNode 9 {prototype:=some 5}
  let t := t.setNode 5 {prototype:=some 17}
  let t := (t.allocate {}).2
  t.setNode resultId {}

def holder (v : V) : Objects.Object := {properties:=[(symbol,.fresh v)]}
def setup (b : Binding) : Memory :=
  match b.box with
  | some v => realm.setNode 3 (holder v)
  | none => realm

def assigned (b : Binding) :=
  (setup b).setNode 0 {prototype:=some 1,properties:=[(ctorKey,.fresh b.value)]}

def after : Binding → Memory
  | .chosen false same =>
    (call 15 (.object (intrinsic same)) [] (assigned (.chosen false same))).2
  | b => assigned b

def trace : Binding → List TypedSpecies.InvocationRecord
  | .chosen false same => [⟨15,.object (intrinsic same),[]⟩]
  | _ => []

def output (b : Binding) (h : Memory) := h.setNode resultId {prototype:=some b.proto}
def ending (b : Binding) := output b (after b)

structure Installed (b : Binding) : Prop where
  box : ∀ v, b.box = some v →
    Objects.Properties.Applied {} symbol (.full (.fresh v)) (holder v) ∧
    (setup b).node 3 = some (holder v)
  write : Changed (setup b) (.write .own b.value) (assigned b)
  own : Get call (assigned b) 0 ctorKey (.object 0) 4 (.normal b.value,assigned b)
  selected : Selected selection (assigned b) 0 (b.choice,after b)
  getter : (after b).extra.calls = trace b

theorem installed (b : Binding) : Installed b := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v tag
    rw [setup,tag]
    exact ⟨Objects.Properties.define_iff.mp rfl,rfl⟩
  · apply TypedSpecies.changed
    cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl
  · apply get_iff.mpr
    cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl
  · apply SpeciesConstructor.run_iff.mp
    cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl
  · cases b with
    | chosen boxed same => cases boxed <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl

structure Reads (b : Binding) : Prop where
  cached : (ending b).extra.calls = trace b
  prototype : Get call (after b) b.ctor (key "prototype") (.object b.ctor) 1
    (.normal (.object b.proto),after b)
  actual : (ending b).node resultId = some {prototype:=some b.proto}
  back : Get call (ending b) resultId ctorKey (.object resultId) 2
    (.normal (.object b.ctor),ending b)

theorem observed (b : Binding) : Reads b := by
  refine ⟨(installed b).getter,?_,?_,?_⟩
  · apply get_iff.mpr
    cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl
  · cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl
  · apply get_iff.mpr
    cases b with
    | chosen boxed same => cases boxed <;> cases same <;> rfl
    | bad boxed _ => cases boxed <;> rfl
    | _ => rfl

-- The operation never calls Math.sin or uses [[Construct]] on it. The missing
-- symbol is searched on the function, Function.prototype and Object.prototype.
theorem math_fallback :
    Get call (setup .math) 4 (key "sin") (.object 4) 1 (.normal (.object 9),setup .math) ∧
    selection.constructible (assigned .math) 9 = false ∧
    Get call (assigned .math) 9 symbol (.object 9) 4 (.normal .undef,assigned .math) ∧
    Selected selection (assigned .math) 0 (.normal 2,assigned .math) :=
  ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl,(installed .math).selected⟩

theorem getter_observable (same : Bool) :
    (after (.chosen false same)).extra.calls = [⟨15,.object (intrinsic same),[]⟩] ∧
    (after (.chosen true same)).extra.calls = [] ∧
    (Binding.chosen false same).choice = (Binding.chosen true same).choice :=
  ⟨rfl,rfl,by cases same <;> rfl⟩

end JsProof.Test262.SmTypedSpecies
