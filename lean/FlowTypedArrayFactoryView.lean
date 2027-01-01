import FlowTypedArrayFactoryBacking

/-!
Look up the actual prototype on the concrete constructor. A validated
view is the one produced by the slots and capacity of the chosen
layout. No user getter can affect this data-property lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayFactoryComposition
open Objects TypedArrays TypedArraySetup Flow.Linear
open TypedArrayFamily (Factory address)
open TypedArrayStates (Layout target targetId bufferId)
open DataViewFlow (Trace)
variable {q : Request} {kind : Element} {f : Factory} {x y : Extent}
  {xs ys : List Action} {w : Witness}


open TypedArrayInstances (PrototypeRead prototype_read)
open TypedArrayFamily (projection)

def prototype (kind : Element) : Code Unit Unit :=
  let h := projection kind .constructor (.named "prototype")
  let ctor := address .constructor kind
  let key := TypedArrayProperties.propertyKey (.named "prototype")
  let unused : Calls Unit := fun _ _ _ h => (.typeError,h)
  fetch (get unused h ctor key (.object ctor) 1) fun result =>
    Flow.Linear.require (result.1 = .normal (.object (address .prototype kind))) (.done ())

theorem prototype_iff :
    Trace (prototype kind) () () () ↔ PrototypeRead kind (address .prototype kind) := by
  constructor
  · intro _; exact prototype_read kind
  · intro gets
    let unused : Calls Unit := fun _ _ _ h => (.typeError,h)
    have got := get_iff.mp (gets unused)
    rw [Trace,Flow.VM.execution_iff,prototype]
    dsimp only
    rw [got,fetch,require_iff]
    exact ⟨rfl,.done⟩

def actual (q : Request) (kind : Element) (f : Factory) :=
  (q.layout kind f).record (.live (q.capacity kind))

def validate (q : Request) (kind : Element) (f : Factory) : Code Unit Witness :=
  let h := (q.layout kind f).store (.live (q.capacity kind))
  match TypedArrays.validate h.slots h.load target with
  | .normal view => Flow.Linear.require (view = actual q kind f) (.done view)
  | _ => .blocked "invalid typed array receiver"

theorem validate_iff :
    Trace (validate q kind f) () w () ↔
      (let h := (q.layout kind f).store (.live (q.capacity kind))
       TypedArrays.validate h.slots h.load target = .normal (actual q kind f)) ∧
      w = actual q kind f := by
  rw [Trace,Flow.VM.execution_iff,validate]
  dsimp only
  generalize TypedArrays.validate _ _ _ = observed
  cases observed with
  | normal view =>
    rw [require_iff,Flow.Runs.done_iff,and_iff_left rfl,Objects.Completion.normal.injEq]
    exact and_congr_right fun eq => ⟨fun same => same.symm.trans eq,fun same => eq.trans same.symm⟩
  | typeError | throwValue =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad

end JsProof.Test262.TypedArrayFactoryComposition
