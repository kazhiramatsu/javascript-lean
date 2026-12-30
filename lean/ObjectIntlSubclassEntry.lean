import ObjectIntlSubclassArguments
import ObjectFunctionDispatch
import ObjectInvoke

/-!
Reduce direct member calls and intrinsic.prototype.method.call on both
objects to the same target. This is a statement for any implementation
of the method, including abrupt or stateful implementations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Options (field)
open Temporal.Target (plain classObject Instance instance_of)
open ConstructorRealm (instanceObject)

def invoke (api : FunctionDispatch.Invoke Unit) (r : Boxing.Realm Unit) : Invocation.Operations Unit :=
  ⟨r,fun h i k obj => get plain h i k obj 4,fun _ i => decide (i = 4),api⟩

def forward (api : FunctionDispatch.Invoke Unit) (k : Kind) (h : Memory)
    (receiver : Value) (args : List Value) : Option (Outcome Unit Value) := do
  let target ← get plain h 2 (field k.property) (.object 2) 1
  target.bind fun f t => do
    let .object ref := f | none
    let method ← get plain t ref (field "call") f 2
    method.bind fun fn heap => do
      guard (fn = .object 5)
      FunctionDispatch.run (fun _ i => decide (i = 4)) (fun _ _ => none) api
        heap receiver (.call args) f

structure Methods (k : Kind) (only : Bool) (receiver : ObjectId) : Prop where
  inherited : Get plain (state k only) receiver (field k.property) (.object receiver) 4
    (.normal (.object 4),state k only)
  direct : ∀ api r args, Invocation.invoke (invoke api r) (state k only)
    (.object receiver) (field k.property) args =
      api (state k only) 4 (.object receiver) args
  indirect : ∀ api args, forward api k (state k only) (.object receiver) args =
    api (state k only) 4 (.object receiver) args
  qualified : brands k only receiver k.service.name = true

theorem methods (k : Kind) (only : Bool) (receiver : ObjectId)
    (live : receiver = custom only ∨ (only = false ∧ receiver = 8)) :
    Methods k only receiver := by
  have methodFound : Get plain (state k only) receiver (field k.property) (.object receiver) 4
      (.normal (.object 4),state k only) := by
    rcases live with rfl|⟨rfl,rfl⟩
    · cases k <;> cases only <;> exact get_iff.mpr rfl
    · cases k <;> exact get_iff.mpr rfl
  refine ⟨methodFound,?_,?_,?_⟩
  · intro api r args
    have go : Invocation.getV (invoke api r) (state k only) (.object receiver)
        (field k.property) = some (.normal (.object 4),state k only) :=
      get_iff.mp methodFound
    rw [Invocation.invoke,go]
    rfl
  · intro api args
    have hit : Get plain (state k only) 2 (field k.property) (.object 2) 1
        (.normal (.object 4),state k only) := by
      cases k <;> cases only <;> exact get_iff.mpr rfl
    rw [forward,get_iff.mp hit]
    cases k <;> cases only <;> rfl
  · rcases live with rfl|⟨rfl,rfl⟩
    · exact (constructed k only).stored
    · exact (constructed k false).unchanged rfl

def segment := state .segmenter false

structure SegmentsClass : Prop where
  constructor : ∀ r, Lineage.objectGet r segment (.object 7) = some (.normal (.object 3),segment)
  prototype : ∀ r, Lineage.objectGet r segment (.object 6) = some (.normal (.object 2),segment)
  instanceOf : Instance segment 3 9
  call : ∀ (A : Type) (k : ObjectId → List Value → Memory → Option (Outcome Unit A)),
    classBody none [] segment k = some (.typeError,segment)

theorem segmentClass : SegmentsClass := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ _ => forbidden ..⟩
  apply instance_of (proto:=2)
  · exact ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩
  · exact .link (j:=6) (t:=segment) rfl (by decide) (.found rfl)

end JsProof.Objects.Intl.Subclass
