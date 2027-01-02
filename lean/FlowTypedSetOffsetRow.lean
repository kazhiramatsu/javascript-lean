import FlowTypedSetOffsetPort

/-! Ordinary sources use the same state for offset conversion, indexed
reads and scalar writes. Keep the source node and receiver checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffsetComposition
open TypedSetOffset
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (remote End)
open Objects.DataViews (Bytes)
open TypedSetCopy (slots load)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code effect sequence isolate)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Arg} {i : Nat}
  {f : Factory} {e : Element} {k : Family} {xs ys : Column} {s : Supply} {r : Row}
  {p : TypedSetOffset.Program}
open Objects (Object)
open TypedSetStore (image)
open Flow.Linear (require)
open TypedArrayFactoryComposition (required)
variable {o : Object} {z : End (State TypedSetOffset.Trace)}

def arrayPort (r : Row) (k : Family) :=
  TypedSetStoreComposition.port (dispatch r.offset.hooks.call) r.offset.hooks k

theorem array_models (r : Row) (k : Family) : Models (arrayPort r k) (r.ops k) :=
  TypedSetStoreComposition.models (a := r.offset.hooks) (dispatches _) k r.initial.length

def finish (r : Row) (o : Object) (z : End (State TypedSetOffset.Trace)) : Code Unit Unit :=
  require (z.phase = .result) <| require (z.status = .normal) <|
  require (z.heap.extra.data = r.offset.calls) <|
  require (z.heap.extra.detached = false) <| require (z.heap.node 0 = some o) <|
  expect (image r.initial z.heap.extra.edits = r.expected)

theorem finish_iff : Trace (finish r o z) () () () ↔
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = r.offset.calls ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some o ∧
    image r.initial z.heap.extra.edits = r.expected := by
  rw [finish,required,required,required,required,required,expect_iff]

def Copied (r : Row) (k : Family) (o : Object) (e : Element) (f : Factory) :=
  Representative (r.ops k) r.initial.length e f ∧
  ∃ z, Execution (arrayPort r k) r.context (r.ops k) (r.offset.heap o) .start z ∧
    Trace (finish r o z) () () () ∧ Built r.initial z.heap.extra.edits e f

theorem copied_iff : Copied r k o e f ↔ Ordinary r k o e f := by
  constructor
  · rintro ⟨layout,z,run,post,stores⟩
    obtain ⟨atEnd,status,log,live,src,cells⟩ := finish_iff.mp post
    exact ⟨layout,z,(execution_iff (array_models r k)).mp run,atEnd,status,log,live,src,cells,
      built_iff.mp stores⟩
  · rintro ⟨layout,z,run,atEnd,status,log,live,src,cells,stores⟩
    exact ⟨layout,z,(execution_iff (array_models r k)).mpr run,
      finish_iff.mpr ⟨atEnd,status,log,live,src,cells⟩,built_iff.mpr stores⟩

def Routed (k : Family) (e : Element) (f : Factory) (le : Bool) (h : Bytes)
    (r : Row) (s : Supply) :=
  match s,r.fromArg,r.result with
  | .inlineArray,.literal xs,false => Copied r k (ordinary false xs) e f
  | .pair xs _,.first,true => Copied r k (ordinary false xs) e f
  | .pair _ ys,.second,true => Copied r k (ordinary true ys) e f
  | .fixed xs,.first,false => Assigned r xs e f le h
  | _,_,_ => False

theorem routed_iff : Routed k e f le h r s ↔ Invoked k e f le h r s := by
  constructor
  · unfold Routed
    split
    · intro ready; exact .literal (by assumption) (by assumption) (copied_iff.mp ready)
    · intro ready; exact .first (by assumption) (by assumption) (copied_iff.mp ready)
    · intro ready; exact .second (by assumption) (by assumption) (copied_iff.mp ready)
    · intro ready; exact .typed (by assumption) (by assumption) (assigned_iff.mp ready)
    · exact False.elim
  · intro ok
    cases ok with
    | literal src result copied | first src result copied | second src result copied =>
      unfold Routed
      rw [src,result]
      exact copied_iff.mpr copied
    | typed src result written =>
      unfold Routed
      rw [src,result]
      exact assigned_iff.mpr written

end JsProof.Test262.TypedSetOffsetComposition
