import Test262TypedInputHooksEffects
import Test262TypedGetterObserve

/-!
A one-element dense Array is consumed through its actual iterator. The
valueOf callback is the only place a counter increment can occur.
Keep the final placement, raw cell and ordered invocation log.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 2200
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified)
open TypedArraySetup (Request Built Detached)
open TypedArrayStates (Layout)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish increment nat)
open TypedGetter (Small)

open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedStaticGate.Id (arrayProto src record valueOf)
open TypedInput (request)
open TypedInputCells (State Memory Event Place Stored compatible ops base emit
  unsupported member stored)
open TypedInputHooks (Shape sample literal)

def input := Arrays.build (some arrayProto) 1 [some sample]

def initial : Memory :=
  (base input).setNode record (TypedStaticGate.ordinary.put Conversion.valueOfKey
    (.fresh (.object valueOf)))

def call (big : Bool) : Calls State := fun fn self args h =>
  if self = sample then
    if fn = valueOf ∧ args = [] then
      (.normal (.primitive (literal big 9)),emit h .valueOf)
    else unsupported h
  else TypedInputHooks.call .direct .array fn self args h

def location : Place := ⟨initial.nodes.length,initial.nodes.length+3,1⟩

def expected := [Event.openIt,.advance,.advance,.valueOf]

abbrev Healthy (big : Bool) (out : End State) :=
  out.phase = .result ∧ out.status = .normal (.object location.target) ∧
  out.heap.extra.bad = false ∧ out.heap.extra.raw = [literal big 9] ∧
  out.heap.extra.place = some location ∧ out.heap.extra.log = expected

def check (big : Bool) :=
  match evaluate (ops big (call big)) .int8 request 16 initial with
  | none => false
  | some out => decide (Healthy big out)

set_option maxHeartbeats 1200000 in
theorem forms (big : Bool) : check big = true := by cases big <;> decide +kernel

def count (s : State) :=
  (s.log.filter (fun ev => decide (ev = Event.valueOf))).length

structure Constructed (big : Bool) (e : Element) (out : End State) : Prop where
  array : Arrays.literal (some arrayProto) [some sample] = some input
  first : count initial.extra = 0
  action : Constructs (ops big (call big)) e request initial out
  unique : ∀ other, Constructs (ops big (call big)) e request initial other → other = out
  healthy : Healthy big out
  image : Stored location e out.heap.extra.raw [literal big 9]
  last : count out.heap.extra = 1

theorem constructed {big : Bool} {e : Element} (kind : TypedArrayWrite.isBig e = big) :
    ∃ out, Constructed big e out := by
  have ok := forms big
  rw [check] at ok
  cases result : evaluate (ops big (call big)) .int8 request 16 initial with
  | none => rw [result] at ok;cases ok
  | some out =>
    rw [result] at ok
    have ok : Healthy big out := of_decide_eq_true ok
    have raw := ok.2.2.2.1
    have events := ok.2.2.2.2.2
    have ran := (compatible _ _ _ e).construction (TypedArrays.ObjectInput.evaluated result)
    refine ⟨out,rfl,rfl,ran,fun _ other => other.unique ran,ok,?_,?_⟩
    · rw [raw]
      refine stored (show location.count ≤ 10 from (show 1 ≤ 10 by decide)) (Nat.le_refl 1) ?_
      have exactOne := TypedInputHooks.exact_first (n:=9) (by decide) e
      rw [kind] at exactOne
      exact TypedColumn.normalize_iff.mpr (.cons (TypedColumn.lane_iff.mp exactOne) .nil)
    · unfold count
      rw [events]
      rfl
end JsProof.Test262.TypedOwnInfinity
