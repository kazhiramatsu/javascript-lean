import Test262SmTypedOffsetWrapper
import ObjectDefineProperty

/-!
Define an own accessor using the actual descriptor object. Only the getter is supplied. The original accessor would return the backing object. The new non-configurable, non-enumerable property throws a fresh error on an ordinary read with the exact receiver. The sort function still resolves along the prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoisonBuffer
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)
open SmTypedSet (config live bytesOf)
open FunctionNew (Store deny)
open TypedArrayIndex (Classified fetch)
open Values (Text)
open GeneratorMeta (fn hidden ascii)


def slot := key "buffer"

def typed : Objects.Object :=
  {prototype:=some 0, properties:=[
    (slot,.accessor (some 37) none false true),
    hidden "sort" (.object TypedSort.method.id) true]}

def holder : Objects.Object := {prototype:=some 2}
def getter : Descriptor := .accessor (some 5) none false false
def locked := holder.put slot getter

def fields : Objects.Object :=
  {prototype:=some 0, properties:=[(key "get",.fresh (.object 5))]}

def realm (o : Objects.Object) : Store :=
  let blank : Objects.Object := {}
  let head := [blank,typed,{prototype:=some 1},fields,fn 0 "" 0,
    fn 4 "get" 0,{prototype:=some 0}]
  let tail := head ++ List.replicate 22 blank ++ [fn 4 "sort" 1] ++
    List.replicate 7 blank ++ [fn 4 "get buffer" 0] ++ List.replicate 28 blank
  ⟨tail ++ [{prototype:=some 0},o],()⟩

def before := realm holder
def installed := realm locked

def trap (message : Text) : Calls Unit := fun i v args h =>
  if i = 5 ∧ v = target ∧ args = [] then
    let (j,u) := h.allocate (SmTypedClone.thrown message)
    (.throwValue (.object j),u)
  else if i = 37 ∧ v = target ∧ args = [] then
    (.normal (.object bufferId),h)
  else (.typeError,h)

def hooks : Objects.Properties.Hooks Unit := ⟨deny,fun _ i => i == 5⟩
def requested : Objects.Properties.Fields := {getter:=some (some 5)}

structure Installed : Prop where
  numeric : Classified slot .ordinary
  brand : before.node bufferId = some {prototype:=some 0}
  prior : before.node targetId = some holder
  original : ∀ m, Get (trap m) before targetId slot target 3
    (.normal (.object bufferId),before)
  fields : Objects.Properties.toDescriptor hooks before 2 (.object 3) =
    some (.normal requested,before)
  done : Objects.Properties.defineProperty .object hooks before 2 target slot (.object 3) =
    some (.normal target,installed)
  current : installed.node targetId = some locked
  descriptor : locked.own slot = some getter
  function : installed.node TypedSort.method.id = some (fn 4 "sort" 1)
  method : ∀ op : Calls Unit, Get op installed targetId (key "sort") target 3
    (.normal (.object TypedSort.method.id),installed)

theorem defined : Installed :=
  ⟨TypedArrayIndex.classified_iff.mp rfl,rfl,rfl,fun _ => get_iff.mpr rfl,
    rfl,rfl,rfl,rfl,rfl,fun _ => get_iff.mpr rfl⟩

theorem wrong_key {a : Snapshot} (id : a.record.id = targetId) (message : Text) :
    fetch (trap message) a installed slot target 3 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown message)).2) := by
  rw [TypedArrayIndex.ordinary_fetch defined.numeric,id]
  rfl

end JsProof.Test262.SmTypedPoisonBuffer
