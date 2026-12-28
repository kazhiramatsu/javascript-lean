import Test262ArraySizeRealm
import Test262SpeciesHeap

/-!
Use the same host realm allocation as the array species profile.
The receiver inherits from the other realm's Array.prototype. Range
failure in ArraySetLength allocates an exception in the executing
Script's realm. Its inherited constructor is inspected by identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)

namespace Foreign

abbrev World := SpeciesScripts.Realm
def foreign := SpeciesScripts.foreignHeap SpeciesScripts.initial
def otherArray := SpeciesScripts.initial.nodes.length + 3
def otherPrototype := SpeciesScripts.initial.nodes.length + 2
def localRange := foreign.nodes.length
def here := localRange + 1
def otherRange := localRange + 2
def there := localRange + 3
def global := localRange + 4
def arrayId := localRange + 5

def functionObject (proto : ObjectId) :=
  ({} : Object).put (key "prototype") (.data (.object proto) false false false)

def receiver := Arrays.build (some otherPrototype) 0 []

def start : World :=
  let (_,h) := foreign.allocate (functionObject here)
  let (_,h) := h.allocate (localProto localRange)
  let (_,h) := h.allocate (functionObject there)
  let (_,h) := h.allocate (localProto otherRange)
  let (_,h) := h.allocate (({} : Object).put (key "Array") (.data (.object otherArray) true false true))
  (h.allocate receiver).2

theorem located (call : Calls SpeciesScripts.State) :
    SpeciesScripts.kind foreign ArrayScripts.arrayCtor = .array 0 ∧
    SpeciesScripts.kind foreign otherArray = .array 1 ∧
    Get call start global (key "Array") (.object global) 1 (.normal (.object otherArray),start) ∧
    Get call start otherArray (key "prototype") (.object otherArray) 1
      (.normal (.object otherPrototype),start) ∧
    Arrays.Constructs (some otherPrototype) [] (some receiver) ∧
    start.node arrayId = some receiver ∧ receiver.prototype = some otherPrototype ∧
    here ≠ there ∧ localRange ≠ otherRange :=
  ⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,Arrays.construct_iff.mp rfl,rfl,rfl,
    by decide,by decide⟩

def allocated := SetLength.range here start
def faultId := start.nodes.length

theorem current_error (call : Calls SpeciesScripts.State) :
    allocated.1 = .throwValue (.object faultId) ∧ start.node faultId = none ∧
    allocated.2.node arrayId = some receiver ∧
    allocated.2.node faultId = some {prototype:=some here} ∧
    Get call allocated.2 faultId (key "constructor") (.object faultId) 2
      (.normal (.object localRange),allocated.2) ∧
    ¬ Get call allocated.2 faultId (key "constructor") (.object faultId) 2
      (.normal (.object otherRange),allocated.2) := by
  refine ⟨rfl,rfl,rfl,rfl,get_iff.mpr rfl,?_⟩
  intro wrong
  have same := get_iff.mp wrong
  have hit : get call allocated.2 faultId (key "constructor") (.object faultId) 2 =
      some (.normal (.object localRange),allocated.2) := rfl
  have conflict := hit.symm.trans same
  injection conflict with pair
  injection pair with result _
  injection result with obj
  injection obj with eq
  exact (show localRange ≠ otherRange from by decide) eq

def overflow (n : Number) := SetLength.compare n n = false

theorem failed {n : Number} (bad : overflow n) (strict : Bool) :
    Invoked (methods here) arrayId (.assign strict (.primitive (.number n))) start
      (.throwValue (.object faultId),allocated.2) := by
  have converted : SetLength.Converted (methods here).numbers (.primitive (.number n)) start
      (.normal n,start) := .value rfl rfl
  have failure : Applied (methods here).numbers here arrayId
      {value:=some (.primitive (.number n))} start allocated :=
    SetLength.before_validation rfl converted converted bad
  refine ⟨allocated,?_,SetLength.report_abrupt _ _ _ _⟩
  exact SetLength.Sets.write (o:=receiver) rfl rfl failure

end Foreign
end JsProof.Test262.ArraySize
