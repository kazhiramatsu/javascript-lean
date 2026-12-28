import Test262TypedWindowRead

/-!
Use OrdinaryToPrimitive through the exotic-conversion wrapper.
A failed conversion carries its exact heap. The numerical window
depends on the source length and its fixed or tracking slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

abbrev Event := ObjectId × V × List V
abbrev Memory := Heap (List Event)

def object (name : Key) (method : ObjectId) :=
  ({prototype:=some 0} : Object).put name (.fresh (.object method))

def initial : Memory :=
  let root := ({} : Object).put Conversion.valueOfKey (.data (.object 1) true false true)
  ⟨[root, {}, {}, object Conversion.valueOfKey 2, object Conversion.valueOfKey 6,
    object Conversion.toStringKey 7, {}, {}, {}],[]⟩

def emit (h : Memory) (fn : ObjectId) (self : V) (xs : List V) : Memory :=
  {h with extra:=(fn,self,xs)::h.extra}

def raise (h : Memory) : Outcome (List Event) V :=
  let (id,t) := h.allocate {prototype:=some 8}
  (.throwValue (.object id),t)

def invoke (env : Setup) : Calls (List Event) := fun fn self args h =>
  let t := emit h fn self args
  match fn,env with
  | 1,_ => (.normal self,t)
  | 2,.plain n => (.normal (num n),t)
  | 6,.throwing | 7,.throwing => raise t
  | _,_ => (.typeError,t)

def coercion (env : Setup) : Conversion.Operations (List Event) where
  get h i k := get (invoke env) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2 ∨ v = .object 6 ∨ v = .object 7)
  call h v self args := do
    let .object i := v | none
    return invoke env i self args h

def ops (env : Setup) := TypedRange.operations (fun _ => none) (coercion env) false

def slot (auto : Bool) (n : Nat) := if auto then none else some n

def evaluate (env : Setup) (n : Nat) (auto : Bool) (q : Request) :=
  let dummy := View.mk .int8 0 0 (slot auto n)
  TypedArrays.Window.convert (ops env) dummy q n initial

variable {a : Input} {e : Element} {f : Factory} {q : Request}
  {env : Setup} {mem : Bytes} {le : Bool} {out : Outcome (List Event) Span}

theorem evaluated (ready : TypedArrayIndex.Prepared a.sample e f le mem) :
    evaluate env a.cells.length (tracks f) q = some out ↔
    TypedArrays.Window.Prepared (ops env) (original a e f) q initial out := by
  rw [← TypedArrays.Window.prepared_iff,TypedArrays.Window.prepare,
    TypedArrays.Window.ordinary_length _ (TypedSpecies.length ready)]
  exact Iff.rfl

theorem object_cast (n : Nat) :
    Conversion.Exotic.Converts (coercion (.plain n)) Symbols.Constant.toPrimitive.id
      initial (some .number) (.object normalId)
      (.normal (num n),emit initial 2 (.object normalId) []) :=
  Conversion.Exotic.run_iff.mp rfl

theorem throw_first :
    Conversion.Exotic.Converts (coercion .throwing) Symbols.Constant.toPrimitive.id
      initial (some .number) (.object firstId)
      (raise (emit initial 6 (.object firstId) [])) :=
  Conversion.Exotic.run_iff.mp rfl

theorem throw_second :
    Conversion.Exotic.Converts (coercion .throwing) Symbols.Constant.toPrimitive.id
      initial (some .number) (.object secondId)
      (raise (emit (emit initial 1 (.object secondId) []) 7 (.object secondId) [])) :=
  Conversion.Exotic.run_iff.mp rfl
end JsProof.Test262.TypedWindow
