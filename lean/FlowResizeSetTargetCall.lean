import FlowResizeSetTargetInput
import FlowResizeSetTargetStop
import Test262TypedRABSetTargetCall

/-! A successful copy updates the block's data field. On overflow,
length was read but no element is written. A proxy rejection is
separate from this range failure. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open IteratorResize (Region)
open TypedRABSetTarget (Packet Argument Expected)
open TypedRABSetSource (entries toIndex)
open TypedRABSetSource.Dense (ops context state slots object)
open Flow.TypedTransfer (Execution execution_iff)
open ByteConversions (Column)
variable {w : Witness} {r : Region} {e : Element} {le : Bool}
  {b t : Block} {xs ys p q : Packet} {x : Option Nat} {arg : Argument} {exit : Expected}
open Flow.Linear (fetch)
open ResizeSetSource (Packed packed_iff)

def Literal (ys : Column) :=
  Trace (fetch (Objects.Arrays.literal none (slots ys)) .done) () (object ys) ()

theorem literal_iff {vs : Column} :
    Literal vs ↔ Objects.Arrays.literal none (slots vs) = some (object vs) := by
  rw [Literal,Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read]

def TooLong (w : Witness) (le : Bool) (b : Block) (x : Option Nat) (ys : Column) :=
  Execution (ResizeSetSource.port w le) (context w x) (ops w le) (state ys b.data)
    .start ⟨.range,.rangeError,state ys b.data⟩

theorem tooLong_iff {vs : Column} :
    TooLong w le b x vs ↔ TypedRABSetTarget.TooLong w le b x vs :=
  execution_iff (ResizeSetSource.models w le)

def Copied (r : Region) (e : Element) (le : Bool) (b : Block) (xs : Packet)
    (x : Option Nat) (exit : Expected) (t : Block) :=
  Prepared e xs ∧ match exit with
    | .returns => ∃ h, Packed (r.record e b) le x (entries e xs) b.data h ∧ t = {b with data:=h}
    | .range => Literal (entries e xs) ∧ TooLong (r.record e b) le b x (entries e xs) ∧ t = b
    | .type => False

theorem copied_iff : Copied r e le b xs x exit t ↔
    TypedRABSetTarget.Copied r e le b xs x exit t := by
  constructor
  · rintro ⟨prep,run⟩
    cases exit with
    | returns =>
      obtain ⟨_,stores,rfl⟩ := run
      exact .placed (prepared_iff.mp prep) (packed_iff.mp stores)
    | range =>
      obtain ⟨built,refused,rfl⟩ := run
      exact .excessive (prepared_iff.mp prep) (literal_iff.mp built) (tooLong_iff.mp refused)
    | type => cases run
  · intro ok
    cases ok with
    | placed prep stores => exact ⟨prepared_iff.mpr prep,_,packed_iff.mpr stores,rfl⟩
    | excessive prep built refused =>
      exact ⟨prepared_iff.mpr prep,literal_iff.mpr built,tooLong_iff.mpr refused,rfl⟩

def Called (r : Region) (e : Element) (le : Bool) (b : Block) (arg : Argument)
    (x : Option Nat) (exit : Expected) (t : Block) : Prop :=
  match arg with
  | .array xs => Copied r e le b xs x exit t
  | .proxy => Rejected r e le b x ∧ exit = Expected.type ∧ t = b

theorem called_iff :
    Called r e le b arg x exit t ↔ TypedRABSetTarget.Called r e le b arg x exit t := by
  constructor
  · cases arg with
    | array => exact fun ok => .array (copied_iff.mp ok)
    | proxy =>
      rintro ⟨ok,rfl,rfl⟩
      exact .proxy (rejected_iff.mp ok)
  · intro ok
    cases ok with
    | array done => exact copied_iff.mpr done
    | proxy err => exact ⟨rejected_iff.mpr err,rfl,rfl⟩

theorem abrupt (ok : Called r e le b arg x exit t) (error : exit ≠ .returns) : t = b := by
  cases arg with
  | proxy => exact ok.2.2
  | array xs =>
    cases exit with
    | returns => exact (error rfl).elim
    | range => exact ok.2.2.2
    | type => exact False.elim ok.2

end JsProof.Test262.ResizeSetTarget
