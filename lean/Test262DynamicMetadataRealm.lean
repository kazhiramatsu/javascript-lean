import Test262DynamicFunction
import ObjectTag
import Test262PrototypeGuards

/-! Empty CreateDynamicFunction in a host allowing string compilation.
FunctionInstance reserves Symbol.hasInstance at identity zero. The
well-known @@toStringTag used by the independent brand rule maps to 1. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicMetadata
open Objects
open FunctionInstance (Store Extra invoke callable)
open DynamicFunction (Form Code install base dynamicId)
open FunctionGate (functionId methodId)
open BoundInvocation (key)

def code : Code := ⟨[],.implicit⟩
def initial := install code
def create (m : Form) := DynamicFunction.Builder.mk m []

def Made (m : Form) : Prop :=
  DynamicFunction.target m = functionId ∧
  DynamicFunction.Created ⟨[],[]⟩ (create m) (.created code) ⟨[],[]⟩ ∧
  initial.node dynamicId = some (DynamicFunction.dynamicNode code) ∧
  callable initial dynamicId = true

theorem made (m : Form) : Made m := by
  refine ⟨DynamicFunction.ordinary_target m,?_,DynamicFunction.installed code,rfl⟩
  cases m <;> exact DynamicFunction.construct_iff.mp rfl

def Read (i : ObjectId) (k : Key) (v : Objects.Value) : Prop :=
  Get invoke initial i k (.object i) 3 (.normal v,initial)

theorem constructor_read : Read dynamicId (key "constructor") (.object functionId) :=
  get_iff.mpr rfl

theorem method_read : Read dynamicId (key "call") (.object (methodId .call)) ∧
    callable initial (methodId .call) = true :=
  ⟨get_iff.mpr rfl,rfl⟩

theorem method_length :
    Read (methodId .call) Assign.lengthKey (.primitive (.number (.ofNat 1))) :=
  get_iff.mpr rfl

def tag : Key := .symbol 1

def route : Key → Key
  | .symbol 0 => tag
  | .symbol 1 => .symbol 0
  | k => k

theorem route_inverse (k : Key) : route (route k) = k := by
  match k with
  | .string _ | .symbol 0 | .symbol 1 | .symbol (_+2) => rfl

def brand : Tagging.Operations Extra where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun h i => {callable := callable h i}
  get := fun h i k v => Objects.get invoke h i (route k) v 3

theorem tag_disjoint : route Tagging.tagKey = tag ∧ tag ≠ FunctionInstance.hook :=
  ⟨rfl,by decide⟩

theorem tag_missing : Read dynamicId tag .undef := get_iff.mpr rfl

def label := Assignments.ascii "[object Function]"

theorem function_label : Tagging.Describes brand initial (.object dynamicId)
    (.normal (.primitive (.text label)),initial) :=
  Tagging.sound rfl

end JsProof.Test262.DynamicMetadata
