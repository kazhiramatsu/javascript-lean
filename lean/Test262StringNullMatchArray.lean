import Test262StringNullMatchRealm
import ObjectArrayDefine

/-! RegExpBuiltinExec result for a successful capture-free match.
The length-only array acquires index, input, 0 and groups in that
order. The zero slot is already within the array's length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullMatch
open Objects
open Values (Text Number)
open StringNullHook (text)
abbrev Found := Strings.FirstPattern.Result
open PrimitiveHome (key)

def number (i : Nat) := Objects.Value.primitive (.number (.ofNat i))
def descriptor (v : Objects.Value) := Objects.Properties.Fields.full (.fresh v)
def empty := Arrays.build (some 1) 1 []
def numbered (i : Nat) := empty.put (key "index") (.fresh (number i))
def received (s : Text) (i : Nat) := (numbered i).put (key "input") (.fresh (text s))
def captured (s : Text) (i : Nat) (v : Text) :=
  (received s i).put (Assign.indexKey 0) (.fresh (text v))
def array (s : Text) (i : Nat) (v : Text) :=
  (captured s i v).put (key "groups") (.fresh .undef)

structure Formed (s : Text) (i : Nat) (v : Text) : Prop where
  initial : Arrays.lengthOf empty = some (1,true)
  idx : Objects.Properties.Applied empty (key "index") (descriptor (number i)) (numbered i)
  input : Objects.Properties.Applied (numbered i) (key "input") (descriptor (text s)) (received s i)
  valid : Objects.Properties.Allowed (received s i).extensible
    ((received s i).own (Assign.indexKey 0)) (descriptor (text v)) (.fresh (text v))
  slot : Arrays.defineSlot (received s i) 1 true (Assign.indexKey 0) (.fresh (text v)) =
    some (captured s i v)
  groups : Objects.Properties.Applied (captured s i v) (key "groups") (descriptor .undef)
    (array s i v)
  complete : Arrays.lengthOf (array s i v) = some (1,true) ∧
    (array s i v).own (key "input") = some (.fresh (text s)) ∧
    (array s i v).own (key "groups") = some (.fresh .undef)

theorem formed (s : Text) (i : Nat) (v : Text) : Formed s i v :=
  ⟨rfl,Objects.Properties.define_iff.mp rfl,Objects.Properties.define_iff.mp rfl,
    Objects.Properties.validate_iff.mp rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl,rfl⟩

def output : ObjectId := 42
def afterResult (k : Kind) (s : Text) : Found → StringScripts.World
  | .miss => world k
  | .hit i v => ((world k).allocate (array s i v)).2

structure Produced (k : Kind) (s : Text) (i : Nat) (v : Text) : Prop where
  fresh : (world k).node output = none ∧ ((world k).allocate (array s i v)).1 = output
  fields : Formed s i v
  result : (afterResult k s (.hit i v)).node output = some (array s i v)
  entry : Get (call k) (afterResult k s (.hit i v)) output (Assign.indexKey 0) (.object output)
    3 (.normal (text v),afterResult k s (.hit i v))
  position : Get (call k) (afterResult k s (.hit i v)) output (key "index") (.object output)
    3 (.normal (number i),afterResult k s (.hit i v))

theorem produced (k : Kind) (s : Text) (i : Nat) (v : Text) : Produced k s i v := by
  cases k <;> exact ⟨⟨rfl,rfl⟩,formed ..,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StringNullMatch
