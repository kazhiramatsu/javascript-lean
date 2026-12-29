import Test262TypedRABPrototypeRead
import ObjectPrototypeAPI
import Test262TypedArrayIndexKey

/-!
Project unmodified primordials to the receiver's ordinary shape and
the inherited __proto__ accessor. The fresh proposed prototype really
does expose the numeric spelling through ordinary search. The internal
methods still classify the spelling independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Prototypes (legacyKey legacySetter)
open Assign (indexKey)

def receiver : Object := {prototype := some 2}
def accessor := Descriptor.accessor (some 5) (some 6) false true
def parent (p : Program) :=
  ({prototype:=some 4} : Object).put (indexKey p.index) (.fresh (.primitive (.text p.inherited)))

def realm (p : Program) : Heap Unit :=
  ⟨[{},receiver,{prototype:=some 3},{prototype:=some 4},
    {properties:=[(legacyKey,accessor)]},{},{},parent p],()⟩

def changed (p : Program) := Prototypes.replace (realm p) 1 receiver (some 7)

def call : Calls Unit
  | 6,this,[proto],h => (legacySetter Proxies.inert h this proto).getD (.typeError,h)
  | _,_,_,h => (.typeError,h)

structure Installed (p : Program) : Prop where
  key : TypedArrayIndex.Classified legacyKey .ordinary
  found : Search (realm p) 1 legacyKey 4 (some ⟨4,accessor⟩)
  invoked : legacySetter Proxies.inert (realm p) (.object 1) (.object 7) =
    some (.normal .undef,changed p)
  assigned : Objects.Set call (realm p) 1 legacyKey (.object 7) (.object 1) 4
    (.normal true,changed p)
  output : (changed p).node 1 = some {receiver with prototype := some 7}
  inherited : Search (changed p) 1 (indexKey p.index) 2
    (some ⟨7,.fresh (.primitive (.text p.inherited))⟩)

theorem installed (p : Program) : Installed p := by
  refine ⟨TypedArrayIndex.classified_iff.mp rfl,search_iff.mpr rfl,rfl,
    Objects.set_iff.mpr rfl,rfl,?_⟩
  exact .parent (o:={receiver with prototype:=some 7}) rfl rfl rfl
    (.own (o:=parent p) rfl (Object.own_put ..))
end JsProof.Test262.TypedRABPrototype
