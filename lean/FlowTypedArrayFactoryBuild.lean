import FlowTypedArrayFactoryView

/-!
Build a view without a proposed result. Successful execution gives
both the operational construction evidence and the unique record that
clients use for byte initialization, index lookup, or detachment.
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


theorem followed {A : Type} {x : Code Unit Unit} {k : Code Unit A} {a : A} :
    Trace (x.bind fun _ => k) () a () ↔ Trace x () () () ∧ Trace k () a () := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff,
    Trace,Flow.VM.execution_iff]
  exact ⟨fun ⟨⟨⟩,⟨⟩,first,last⟩ => ⟨first,last⟩,fun ⟨first,last⟩ => ⟨(),(),first,last⟩⟩

theorem required {A : Type} {p : Prop} [Decidable p] {k : Code Unit A} {a : A} :
    Trace (Flow.Linear.require p k) () a () ↔ p ∧ Trace k () a () := by
  rw [Trace,Flow.VM.execution_iff,require_iff,Trace,Flow.VM.execution_iff]

def build (q : Request) (kind : Element) (f : Factory) : Code Unit Witness :=
  (setup q kind f).bind fun _ =>
    Flow.Linear.require ((TypedArrayBrands.Node.concrete kind).constructible = true) <|
    (prototype kind).bind fun _ =>
      Flow.Linear.require (q.offset % kind.bytes = 0) (validate q kind f)

theorem build_iff :
    Trace (build q kind f) () w () ↔ Built q kind f ∧ w = actual q kind f := by
  rw [build,followed,setup_iff,required,followed,prototype_iff,required,validate_iff]
  constructor
  · rintro ⟨⟨choice,size,last⟩,ctor,proto,align,valid,eq⟩
    exact ⟨⟨choice,size,last,ctor,proto,align,valid⟩,eq⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨⟨ok.selected,ok.size,ok.final⟩,ok.constructible,ok.prototype,ok.alignment,ok.validated,rfl⟩

theorem built (legal : q.ok kind = true) {flags : TypedArrayFamily.Features}
    (selected : f ∈ factories q.selection flags) :
    Trace (build q kind f) () (actual q kind f) () :=
  build_iff.mpr ⟨TypedArraySetup.built legal selected,rfl⟩

end JsProof.Test262.TypedArrayFactoryComposition
