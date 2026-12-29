import Test262TypedLocaleTag
import ObjectCallbackFrames
import ObjectArrayWrite

/-!
Project the recorded actual receiver to strict or non-strict this
bindings exactly as OrdinaryCallBindThis does. The two fresh wrappers
share a prototype but retain distinct internal primitive slots. Convert
the saved list only after both invocations, in array order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleCapture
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
open TypedLocale (Site)
open TypedLocaleTag (Return)
open ArrayCallback (BindsThis)
open Assign (indexKey lengthKey)
abbrev Log := List (ObjectId × V)
abbrev Memory := Heap Log

def proto : V → Option ObjectId
  | .primitive (.number _) => some 1
  | .primitive (.big _) => some 2
  | _ => none

def record (xs : Log) (i : ObjectId) (x : V) : Log := (i,x)::xs
def box : Assign.Boxing Log := Assign.freshBox proto record

def ordinary (f : ObjectId) : Object :=
  ({prototype:=some 0} : Object).put valueOfKey (.data (.object f) true false true)

def start : Memory := ⟨[{},ordinary 3,ordinary 4,{},{},{}],[]⟩

def slot (i : ObjectId) : Log → Option V
  | [] => none
  | (j,v)::xs => if i = j then some v else slot i xs

def conversion : Conversion.Operations Log where
  get h i k := Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 3 ∨ v = .object 4)
  call h fn self args := do
    guard args.isEmpty
    let .object i := self | none
    let v ← slot i h.extra
    let parent ← proto v
    guard (fn = .object (parent+2))
    return (.normal v,h)

def idSeed (i : Nat) := start.nodes.length+i

def kept (strict : Bool) (i : Nat) (v : V) :=
  if strict then v else Objects.Value.object (idSeed i)

def boundHeap (h : Memory) (x : Datum) : Memory :=
  let (i,t) := h.allocate {prototype:=proto (.primitive x)}
  {t with extra:=record t.extra i (.primitive x)}

def empty := Arrays.build (some 0) 0 []

def first (x : V) := (Arrays.writeElement empty 0 true (indexKey 0) x).2

def second (x y : V) := (Arrays.writeElement (first x) 1 true (indexKey 1) y).2

structure Pushed (x y : V) : Prop where
  created : Arrays.literal (some 0) [] = some empty
  one : Arrays.writeElement empty 0 true (indexKey 0) x = (true,first x)
  afterOne : (first x).own lengthKey = some (Arrays.lengthDesc 1 true)
  two : Arrays.writeElement (first x) 1 true (indexKey 1) y = (true,second x y)
  afterTwo : (second x y).own lengthKey = some (Arrays.lengthDesc 2 true)
  atZero : (second x y).own (indexKey 0) = some (.fresh x)
  atOne : (second x y).own (indexKey 1) = some (.fresh y)

theorem pushed (x y : V) : Pushed x y := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Cast (h : Memory) (x v : V) :=
  Conversion.Exotic.Converts conversion Symbols.Constant.toPrimitive.id h
    (some .number) x (.normal v,h)

structure Pair (strict : Bool) (x y : V) : Prop where
  bound : ∃ h t, BindsThis box 5 start strict x (kept strict 0 x) h ∧
    BindsThis box 5 h strict y (kept strict 1 y) t ∧
    Cast t (kept strict 0 x) x ∧ Cast t (kept strict 1 y) y
  pushes : Pushed (kept strict 0 x) (kept strict 1 y)

theorem fresh : idSeed 0 ≠ idSeed 1 := by decide

theorem captured (strict : Bool) (x y : Datum) (a : TypedLocaleFormat.numeric x = true)
    (b : TypedLocaleFormat.numeric y = true) : Pair strict (.primitive x) (.primitive y) := by
  refine ⟨?_,pushed _ _⟩
  cases strict with
  | true =>
    exact ⟨start,start,.exactValue,.exactValue,
      Conversion.Exotic.run_iff.mp rfl,Conversion.Exotic.run_iff.mp rfl⟩
  | false =>
    refine ⟨boundHeap start x,boundHeap (boundHeap start x) y,?_⟩
    cases x with
    | number | big =>
      cases y with
      | number | big =>
        exact ⟨ArrayCallback.bindThis_iff.mp rfl,ArrayCallback.bindThis_iff.mp rfl,
          Conversion.Exotic.run_iff.mp rfl,Conversion.Exotic.run_iff.mp rfl⟩
      | _ => cases b
    | _ => cases a
end JsProof.Test262.TypedLocaleCapture
