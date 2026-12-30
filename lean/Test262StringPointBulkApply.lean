import Test262StringPointBulkText
import ObjectApplyArguments
import ObjectArgumentLaws

/-! The large argument vector and string remain symbolic. Neither the
runtime argument limit nor available host memory is inferred from the
ECMAScript maximum string length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open Objects.FunctionDispatch.Effects (ordinary applyWith Collected)
open Arrays.DenseForIn (empty)
open StringCodes (Fragment Walk)

def enabled (_ : World) (id : ObjectId) := decide (id = fn)

def invoke (h : World) (id : ObjectId) (_ : Objects.Value) (xs : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  guard (id = fn)
  let (.text s,t) ← StringCodes.walk StringCalls.ops .points h [] xs | none
  return (.normal (.primitive (.text s)),t)

def Passed (n cp : Nat) (piece : Text) (cap : Nat) (h : World) (i : ObjectId) : Prop :=
  let xs := copies n (numeric cp)
  let result := repeated piece n
  Collected (ordinary getter StringCalls.ops) h i cap xs h ∧
  Walk StringCalls.ops .points h [] xs (.text result,h) ∧
  applyWith .function enabled (ordinary getter StringCalls.ops) cap invoke h (.object fn)
    (.primitive .null) (.object i) = some (.normal (.primitive (.text result)),h) ∧
  Text.Representable result ∧ result.length = n * piece.length

theorem passed {h : World} {piece : Text} (ready : Full (numeric cp) o n)
    (node : h.node i = some o) (small : n ≤ Arrays.maxLength) (room : n ≤ cap)
    (frag : Fragment (.ofNat cp) .points piece) (width : piece.length ≤ 2) :
    Passed n cp piece cap h i := by
  have bound : 0 + n * piece.length ≤ 9007199254740991 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul small width) 0) (by decide)
  have chain := (collected ready node small).weaken room
  have walked : Walk StringCalls.ops .points h [] (copies n (numeric cp))
      (.text (repeated piece n),h) :=
    emitted h frag (acc := []) (fun _ bad => by cases bad) bound
  refine ⟨chain,walked,?_,walked.success,units _ _⟩
  have on : enabled h fn = true := decide_eq_true rfl
  rw [chain.call on]
  unfold invoke
  rw [StringCodes.walk_iff.mpr walked]
  rfl

def Applied (n cp : Nat) (piece : Text) (cap : Nat) :=
  ∃ o i h, Loop (numeric cp) (.ofNat n) empty n o ∧ Full (numeric cp) o n ∧
    initial.allocate o = (i,h) ∧ initial.node i = none ∧ h.node i = some o ∧
    Passed n cp piece cap h i

theorem applied {piece : Text} (room : count ≤ cap)
    (frag : Fragment (.ofNat cp) .points piece) (width : piece.length ≤ 2) :
    Applied count cp piece cap := by
  have small : count ≤ Arrays.maxLength := by decide
  obtain ⟨o,pushed,dense⟩ := filled (numeric cp) small
  exact ⟨o,_,_,pushed,dense,rfl,initial.allocate_fresh o,initial.node_allocate o,
    passed dense (initial.node_allocate o) small room frag width⟩

theorem lengths :
    (repeated (Text.encode 0) count).length = 49152 ∧
    (repeated (Text.encode 65536) count).length = 98304 := by
  exact ⟨units _ _,units _ _⟩

end JsProof.Test262.StringPointBulk
