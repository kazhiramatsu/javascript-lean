import ObjectTypedLocaleParts
import ObjectArrayJoin
import Test262TypedLocale

/-!
The source computes a separator with an ordinary two-slot string array.
String.prototype.toString is the identity on primitive strings. Its
inherited toLocaleString delegates to that method in the pristine realm.
A second array of tags uses ordinary join with the computed separator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

open TypedArrays.Locale (formed from_pieces)
open ArrayJoin (Picks render)
set_option exponentiation.threshold 4096
namespace Literal

def textValue (s : Text) : V := .primitive (.text s)

def pair (a b : Text) : Arrays.Slots := [some (textValue a),some (textValue b)]

def world (a b : Text) : Heap Unit :=
  ⟨[{},Arrays.build (some 0) 2 (pair a b)],()⟩

def base : ArraySearch.Ops Unit :=
  ArraySearch.ordinary (fun _ _ _ h => (.typeError,h))
    (fun _ _ => none) (fun h v => do
      let .primitive (.number n) := v | none
      return (.normal (ArraySearch.truncate n),h))

def plain (h : Heap Unit) : V → Option (Outcome Unit Text)
  | .primitive (.text s) => some (.normal s,h)
  | _ => none

def stringOps : TypedArrays.Locale.Ops Unit where
  base := base
  invoke h v _ := do
    let .primitive (.text _) := v | none
    return (.normal v,h)
  text := plain

def joinOps : ArrayJoin.Ops Unit := ⟨base,plain⟩

def tag1 := ascii "hacks1"
def tag2 := ascii "hacks2"

theorem created (a b : Text) :
    Arrays.literal (some 0) (pair a b) = (world a b).node 1 := rfl

def ReadsSeparator (sep : Text) :=
  ∀ args, let ops := stringOps.adapt args
  ArraySearch.toObject ops.base (world [] []) (.object 1) = some (.normal 1,world [] []) ∧
  ArrayJoin.measure ops (world [] []) 1 = some (.normal 2,world [] []) ∧
  Visits ops ⟨1,2,sep⟩ (world [] []) 0 [] (.normal sep,world [] []) 2

theorem reads {sep : Text} (size : sep.length ≤ 9007199254740991) : ReadsSeparator sep := by
  intro args
  let h := world [] []
  have picks : Picks (stringOps.adapt args) 1 h 0 [[],[]] h :=
    .more (v:=textValue []) (t:=h) (u:=h) rfl rfl
      (.more (v:=textValue []) (t:=h) (u:=h) rfl rfl .done)
  have answer : render sep 0 [] [[],[]] = sep := List.append_nil _
  refine ⟨rfl,rfl,?_⟩
  have fit : (render sep 0 [] [[],[]]).length ≤ 9007199254740991 := by rw [answer];exact size
  have hit := formed (p:=⟨1,2,sep⟩) picks rfl fit
  rw [show Plan.separator ⟨1,2,sep⟩ = sep from rfl,answer] at hit
  exact hit

def MakesTags (sep : Text) :=
  ArrayJoin.Executes joinOps (world tag1 tag2) (.object 1) (textValue sep)
    (.normal (render sep 0 [] [tag1,tag2]),world tag1 tag2) 2

theorem makes {sep : Text}
    (size : (render sep 0 [] [tag1,tag2]).length ≤ 9007199254740991) : MakesTags sep := by
  let h := world tag1 tag2
  have picks : Picks joinOps 1 h 0 [tag1,tag2] h :=
    .more (v:=textValue tag1) (t:=h) (u:=h) rfl rfl
      (.more (v:=textValue tag2) (t:=h) (u:=h) rfl rfl .done)
  exact .ready (p:=⟨1,2,sep⟩) (t:=h) rfl (formed picks rfl size)

end Literal
end JsProof.Test262.TypedLocaleFormat
