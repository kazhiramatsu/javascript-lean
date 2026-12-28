import Test262IteratorSearchRead
import ObjectExoticPrimitive

/-!
The ordinary argument object has no exotic primitive conversion.
Its valueOf is still reached by Get and called with zero arguments.
Only that call advances the memory phase. It returns the supplied
number, including a possible negative fromIndex, without reading a cell.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def closure := IteratorResizeCallback.callbackId
def argument := initial.nodes.length
def object := ({} : Object).put Conversion.valueOfKey (.fresh (.object closure))
def start : Memory := (initial.allocate object).2
def update (h : Memory) := {h with extra:={h.extra with resized:=true}}

def inert : Calls State := fun _ _ _ h => (.typeError,h)

def Edit.methods (a : Edit) : Conversion.Operations State where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object closure)
  call h f this args := if f = .object closure ∧ this = .object argument ∧ args = [] then
    some (.normal (.primitive (.number a.value)),update h) else none

def Edit.convert (a : Edit) (h : Memory) (v : V) : Option (Outcome State ArraySearch.Offset) := do
  let (.normal (.primitive (.number n)),t) ←
    Conversion.Exotic.run a.methods Symbols.Constant.toPrimitive.id h (some .number) v | none
  return (.normal (ArraySearch.truncate n),t)

def Case.plan (c : Case) : Plan :=
  ⟨c.buffer,c.region,some ⟨1,c.change.size⟩⟩

def Case.ops (c : Case) (big : Bool) : ArraySearch.Ops State :=
  {IteratorResizeCallback.base c.plan big with convert:=c.change.convert}

theorem installed :
    start.node argument = some object ∧ start.node closure = some {} ∧
    start.extra.resized = false ∧ (update start).extra.resized = true := ⟨rfl,rfl,rfl,rfl⟩

theorem reads (a : Edit) :
    Get inert start argument (.symbol Symbols.Constant.toPrimitive.id) (.object argument)
      start.nodes.length (.normal .undef,start) ∧
    Get inert start argument Conversion.valueOfKey (.object argument)
      start.nodes.length (.normal (.object closure),start) ∧
    a.methods.call start (.object closure) (.object argument) [] =
      some (.normal (.primitive (.number a.value)),update start) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem valueOf (a : Edit) :
    Conversion.Exotic.Converts a.methods Symbols.Constant.toPrimitive.id start (some .number)
      (.object argument) (.normal (.primitive (.number a.value)),update start) := by
  obtain ⟨sym,f,call⟩ := reads a
  exact Conversion.Exotic.FromObject.fallback (get_iff.mp sym) rfl
    (.immediate (.called (get_iff.mp f) rfl call))

theorem change (a : Edit) :
    a.convert start (.object argument) =
      some (.normal (ArraySearch.truncate a.value),update start) := by
  rw [Edit.convert,Conversion.Exotic.run_iff.mpr (valueOf a)]
  rfl

theorem numeric (a : Edit) (h : Memory) (x : Number) :
    a.convert h (.primitive (.number x)) = some (.normal (ArraySearch.truncate x),h) := rfl

theorem phases (c : Case) :
    c.plan.atState start.extra = c.buffer ∧
    c.plan.atState (update start).extra = c.buffer.after c.change.size := ⟨rfl,rfl⟩
end JsProof.Test262.IteratorSearch
