import Test262StringMethodArityRealm
import Test262MethodTraits

/-! Observations preceding the destructive verifyProperty call all
use the method object fetched from the same prototype. Read the
inherited hasOwnProperty and check the descriptor on the method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.StringMethodProbe
open Objects
open Values (Datum Text)
open JsProof.Test262.Properties (Method)
open PrimitiveHome (key)
open MethodFacts (fn functionBase desc value lengthKey)
open StringMethodArity (realm proto owns hit arity)
open JsProof.Test262.Properties (Statement Site Probed)

abbrev table := Properties.standard "String"
def heap (m : Method) := realm m {}

structure Before (m : Method) (call : Calls Unit) : Prop where
  prototype : Get call (heap m) 5 (key "prototype") (.object 5) 1 (.normal (.object 3),heap m)
  receiver : Get call (heap m) 3 (key m.key) (.object 3) 1 (.normal (.object 2),heap m)
  callable : Get call (heap m) 2 (key "hasOwnProperty") (.object 2) 3
    (.normal (.object 4),heap m)
  descriptor : (heap m).node 2 = some (fn m) ∧ (fn m).own lengthKey = some (desc m)
  read : Get call (heap m) 2 lengthKey (.object 2) 1 (.normal (value m),heap m)

theorem before (m : Method) (call : Calls Unit) : Before m call := by
  refine ⟨?_,?_,?_,owns m {},arity m {} call⟩
  · exact ⟨_,.own (o:={prototype := some 1,properties := [(key "prototype",.data (.object 3) false false false)]}) rfl rfl,.data⟩
  · exact ⟨_,.own (o:=proto m) rfl (hit m),.data⟩
  · exact ⟨_,.parent (o:=fn m) (j:=1) rfl rfl rfl
      (.parent (o:=functionBase) (j:=0) rfl rfl rfl
       (.own (o:={properties := [(key "hasOwnProperty",BoxedBrand.link 4)]}) rfl rfl)),.data⟩

end JsProof.Test262.StringMethodProbe
