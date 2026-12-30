import ObjectIntlDateReceiverGate
import ObjectKeys
import ObjectIntlRecord
import Test262Reflexivity

/-!
The functions dictionary contains genuine Date prototype members as own data properties in source order. name enumeration, indexed Get and the inherited call each have an independent heap witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateReceiver
open Options (field)
open Options

def Method.id : Method → ObjectId
  | .all => 4
  | .date => 5
  | .time => 6

def put (builtin : Bool) (o : Object) (m : Method) :=
  o.put (field m.name) (.data (.object m.id) true (!builtin) true)

def table (built : Bool) := methods.foldl (put built) {prototype:=some 0}
def callee : Object := {prototype:=some 1}
def fp : Object := {prototype:=some 0,properties:=[(field "call",.data (.object 7) true false true)]}
def frame : Heap Unit := ⟨[{},fp,table true,table false,callee,callee,callee,{}],()⟩

structure Supplied (m : Method) : Prop where
  read : Get Coercion.reject frame 2 (field m.name) (.object 2) 2
    (.normal (.object m.id),frame)
  created : (table false).own (field m.name) = some (.fresh (.object m.id))
  selected : Get Coercion.reject frame 3 (field m.name) (.object 3) 2
    (.normal (.object m.id),frame)
  forwarded : Get Coercion.reject frame m.id (field "call") (.object m.id) 3
    (.normal (.object 7),frame)

structure Loaded : Prop where
  labels : (table false).ownKeys = methods.map (fun m => field m.name)
  functions : ∀ m, Supplied m

theorem loaded : Loaded := by
  refine ⟨by kernel_rfl,?_⟩
  intro m
  refine ⟨get_iff.mpr ?_,?_,get_iff.mpr ?_,get_iff.mpr ?_⟩
  all_goals cases m <;> kernel_rfl

end JsProof.Objects.Intl.DateReceiver
