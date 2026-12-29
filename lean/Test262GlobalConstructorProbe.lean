import ObjectReflectConstruct
import ObjectConstructorRealm
import ObjectArrayCreate

/-! The pinned isConstructor.js tests a callable by constructing
an ordinary empty function with that candidate as newTarget. The
candidate is never called. The fresh probe heap retains only the
intrinsic slots reachable by these operations. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructor
open Objects
open Objects.Reflection
open FunctionDispatch.Effects (Collected collected_iff)

abbrev Store := Heap Unit

def proto := 2
def target := 3
def candidate := 4
def arrayId := 5

def callableObject : Object := {prototype := some 1}

def initial (supported : Bool) : Store :=
  let builtin := if supported then
      callableObject.put ConstructorRealm.protoKey (.data (.object proto) false false false)
    else callableObject
  { nodes := [{},{prototype := some 0},{prototype := some 0},callableObject,
      builtin,Arrays.build (some 0) 0 []],extra := () }

def enabled (supported : Bool) (_ : Store) (id : ObjectId) :=
  id == target || (id == candidate && supported)

def noCalls : Calls Unit := fun _ _ _ h => (.typeError,h)

def ops : ArraySearch.Ops Unit :=
  ArraySearch.ordinary noCalls (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def realmOps : ConstructorRealm.Ops Unit :=
  ⟨noCalls,fun _ => some ⟨0,1⟩,6⟩

def build : BoundForward.Build Unit := fun h i xs n => do
  guard (i == target && xs.isEmpty)
  ConstructorRealm.create realmOps n h

def probe (supported : Bool) : Option (Outcome Unit Objects.Value) :=
  Construct.run (enabled supported) ops 0 build (initial supported)
    (.object target) (.object arrayId) (some (.object candidate))

theorem invalid (any : BoundForward.Build Unit) :
    Construct.run (enabled false) ops 0 any (initial false)
      (.object target) (.object arrayId) (some (.object candidate)) =
      some (.typeError,initial false) :=
  Construct.invalid_new rfl rfl any

theorem empty_args : Collected ops (initial true) arrayId 0 [] (initial true) :=
  collected_iff.mp rfl

def instanceNode := ConstructorRealm.instanceObject proto
def after := ((initial true).allocate instanceNode).2

theorem allocated :
    ConstructorRealm.Created realmOps candidate (initial true) (.normal 6,after) :=
  ConstructorRealm.create_iff.mp rfl

theorem normal : probe true = some (.normal (.object 6),after) := by
  rw [probe,Construct.collected (i := target) (n := candidate) rfl empty_args]
  change (ConstructorRealm.create realmOps candidate (initial true)).map _ = _
  rw [ConstructorRealm.create_iff.mpr allocated]
  rfl

def helper (supported : Bool) : Option Bool :=
  match probe supported with
  | some (.normal _,_) => some true
  | some (.typeError,_) => some false
  | _ => none

theorem reflects (supported : Bool) : helper supported = some supported := by
  cases supported with
  | false => rw [helper,probe,invalid]
  | true => rw [helper,normal]

end JsProof.Test262.GlobalConstructor
