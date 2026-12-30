import Test262MethodLength
import Test262StringCallRealm
import ObjectStringEntries

/-! Project the length-bearing function separately from the String
prototype and its application to a primitive. Preserve the original
receiver throughout the inherited lookup. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.StringMethodArity
open Objects
open Values (Datum Text)
open JsProof.Test262.Properties (Method)
open PrimitiveHome (key)
open MethodFacts (fn functionBase desc value lengthKey)

def proto (m : Method) : Object :=
  {prototype := some 0, properties := [(key m.key,BoxedBrand.link 2)]}

def realm (m : Method) (o : Object) : Heap Unit :=
  ⟨[{properties := [(key "hasOwnProperty",BoxedBrand.link 4)]},
    functionBase,fn m,proto m,{prototype := some 1},
    {prototype := some 1,properties := [(key "prototype",.data (.object 3) false false false)]},o],()⟩

theorem owns (m : Method) (o : Object) :
    (realm m o).node 2 = some (fn m) ∧ (fn m).own lengthKey = some (desc m) := ⟨rfl,rfl⟩

theorem arity (m : Method) (o : Object) (call : Calls Unit) :
    Get call (realm m o) 2 lengthKey (.object 2) 1 (.normal (value m),realm m o) :=
  MethodFacts.read_length (owns m o).1 (owns m o).2 call

theorem hit (m : Method) : (proto m).own (key m.key) = some (BoxedBrand.link 2) := by
  change (if key m.key = key m.key then some _ else none) = _
  rw [ite_eq_left rfl]

def origin (_ : Objects.Value) : Option ObjectId := some 3

abbrev Unshadowed (s : Text) (m : Method) :=
  StringIndex.own s (StringIndex.base (some 3) s) (key m.key) = none

theorem inherited (m : Method) {s : Text} {o : Object}
    (build : Assign.wrapper origin (.primitive (.text s)) = some o)
    (miss : Unshadowed s m) (call : Calls Unit) :
    Get call (realm m o) 6 (key m.key) (.primitive (.text s)) 2
      (.normal (.object 2),realm m o) := by
  have absent := (StringIndex.wrapper build (key m.key)).trans miss
  have base : o.prototype = some 3 := by
    rw [Assign.wrapper] at build
    split at build
    next => cases build; rfl
    next => cases build
  exact ⟨_,.parent (o:=o) rfl absent base (.own (o:=proto m) rfl (hit m)),.data⟩

end JsProof.Test262.StringMethodArity
