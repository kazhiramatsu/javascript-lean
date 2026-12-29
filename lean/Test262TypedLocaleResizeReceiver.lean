import Test262TypedLocaleResizeProbe
import Test262TypedLocaleCaptureBox

/-!
The saved built-in observes the original primitive even in sloppy code.
Each user call has a fresh, unreachable box when OrdinaryCallBindThis
performs ToObject. The matching internal slot is a local witness. It
cannot be read by another callback in the restricted body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

open TypedLocaleCapture (box start idSeed kept slot boundHeap)
open ArrayCallback (BindsThis)

def Primitive (v x : V) (h : TypedLocaleCapture.Memory) : Prop :=
  x = v ∨ (x = .object (idSeed 0) ∧ slot (idSeed 0) h.extra = some v)

def Receives (strict : Bool) (v : V) :=
  ∃ h, BindsThis box 5 start strict v (kept strict 0 v) h ∧ Primitive v (kept strict 0 v) h

theorem receiver (strict big : Bool) (n : Nat) : Receives strict (emitted big n) := by
  cases strict with
  | true => exact ⟨start,.exactValue,.inl rfl⟩
  | false =>
    cases big with
    | false => exact ⟨boundHeap start (.number (.ofNat n)),
        ArrayCallback.bindThis_iff.mp rfl,.inr ⟨rfl,rfl⟩⟩
    | true => exact ⟨boundHeap start (.big (.ofNat n)),
        ArrayCallback.bindThis_iff.mp rfl,.inr ⟨rfl,rfl⟩⟩

theorem invoke (strict : Bool) (locale : Locale) (p : Plan) (e : Element) (le : Bool)
    (b : Block) (seen n : Nat) (args : List V) :
    let v := emitted (format e).big n
    Receives strict v ∧
    (ops p e le b locale).invoke (frame seen) v args =
      some (.normal (textValue (locale.format v)),frame (seen+1)) :=
  ⟨receiver _ _ _,rfl⟩
end JsProof.Test262.TypedLocaleResize
