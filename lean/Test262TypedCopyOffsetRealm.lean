import Test262TypedCopyOffsetWindow

/-!
The second typed array retains a distinct identity. Both receivers
and the common buffer are simultaneously present at method lookup.
The selected inherited method dispatches on that second receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Span Bound)
open TypedArrays.Ranges (Request Plan prepare copy live Changed Runs)
open ArrayRange (Copy)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)

open TypedStaticStore (record)
open TypedArrayBrands (enter resolve)
open TypedArrayFamily (projection address inherited)

def heap (n : Nat) (e : Element) (f : Factory) : TypedArrayBrands.Store :=
  let h := TypedArrayInstances.initial.push (.buffer (.live (n*e.bytes)))
  (h.push (.typed (record n e f).view)).push (.typed (second n e f).view)

def receiver := Objects.Value.object (targetId+1)

structure Resolved (n : Nat) (e : Element) (f : Factory) : Prop where
  original : (heap n e f).slots targetId = some (record n e f).view
  window : (heap n e f).slots (targetId+1) = some (second n e f).view
  common : (record n e f).view.buffer = (second n e f).view.buffer
  lookup :
    let proto := projection e .prototype (.named "copyWithin")
    let k := TypedArrayProperties.propertyKey (.named "copyWithin")
    ∀ fn : Calls Unit, Get fn proto (address .prototype e) k receiver 2
      (.normal (.object TypedRange.method.id),proto)
  dispatch : ∀ args, TypedArrayBrands.call (heap n e f) (.object TypedRange.method.id) receiver args =
    enter (heap n e f) receiver args .validate
  valid : TypedArrays.validate (heap n e f).slots (heap n e f).load receiver =
    .normal (second n e f)

theorem resolved {n : Nat} (inside : 1 ≤ n) (e : Element) (f : Factory) :
    Resolved n e f := by
  have found : resolve .prototype "copyWithin" = some TypedRange.method := rfl
  obtain ⟨missing,shared⟩ := TypedArrayStates.method_link found
  refine ⟨rfl,rfl,rfl,fun _ => ⟨_,inherited missing shared e,.data⟩,?_,?_⟩
  · intro args
    rw [TypedArrayBrands.call,(TypedArrayBrands.method_flags (heap n e f) found).1]
    dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
    rw [TypedArrayBrands.method_node (heap n e f) found]
    rfl
  · rw [receiver,TypedArrays.read_present (i:=targetId+1) (v:=(second n e f).view) (slots:=(heap n e f).slots) rfl]
    change (if (second n e f).outOfBounds then Objects.Completion.typeError else .normal (second n e f)) = _
    have present := count inside e f
    cases bound : (second n e f).outOfBounds with
    | false => rfl
    | true =>
      rw [TypedArrays.Witness.length,bound] at present
      cases present
end JsProof.Test262.TypedCopyOffset
