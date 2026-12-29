import Test262TypedRelativeColumn
import Test262TypedRange

/-!
Check the global method and its inheritance for every callback. The
borrowed calls fail at the brand check before any index conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)
open IteratorCells (Elements State Memory)
open ArrayAt (Argument Hook)
open TypedArrays.Relative (readAt CheckedAt)
open TypedColumn (normalize image Built ready)

open TypedArrayBrands (resolve call typeName)
open TypedArrayInstances (initial)
open TypedRange (Sequence sequence)

def verify : Program → Bool
  | .calls b => check b
  | .invalid => true

def Available :=
  resolve .prototype "at" = some method ∧
  typeName initial (.object method.id) = "function"

def Rejected (h : TypedArrayBrands.Store) :=
  call h (.object method.id) .undef [] = some (.fail .slot) ∧
  call h (.object method.id) (.primitive .null) [] = some (.fail .slot)

def Borrowed (e : Element) :=
  TypedRange.Lookup "at" method ⟨e,0,none⟩ (.live 0) ∧
  Rejected ((TypedArrayStates.Layout.mk e 0 none).store (.live 0))

def Cases (p : Program) (flags : Features) (half : Bool) :=
  match p with
  | .invalid => Rejected initial ∧
      Sequence (fun _ => Visits Borrowed (Family.numeric.elements half)) flags.direct
  | .calls b => Sequence (fun f => Visits (fun e => Prepared b e f)
      (Family.numeric.elements half)) flags.factories

def Passed (p : Program) :=
  Available ∧ ∀ flags : Features, (p ≠ .invalid → flags.immutable = false) →
    ∀ half, Cases p flags half

theorem rejected (h : TypedArrayBrands.Store) : Rejected h := ⟨rfl,rfl⟩

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine ⟨⟨rfl,rfl⟩,fun flags off half => ?_⟩
  cases p with
  | invalid => exact ⟨rejected _,sequence fun _ _ =>
      TypedArrayFamily.visits_iff.mpr fun e _ => ⟨lookup _ _,rejected _⟩⟩
  | calls b =>
    refine sequence fun f used => TypedArrayFamily.visits_iff.mpr fun e ctor => ?_
    exact prepared (flags:=flags) (half:=half) ok ctor (off (fun no => by cases no)) used

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRelative
