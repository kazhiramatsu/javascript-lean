import Test262TypedRABMapSpeciesRead
import Test262TypedRABCallbackTarget

/-!
The map length is the validated original length. Get is performed
on the resized source for every index, including missing positions.
The callback saves the normalized input, then selects a typed zero
from its receiver regardless of the input. The sink enforces ascending
write positions and performs the actual scalar conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABMapSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorResizeCallback (atIndex concrete normalize emitted)
open IteratorStable (Rule Writes empty)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Invocation Trail Event)
open TypedSpecies (resultId)
open TypedRABCallback (value Stored stored)

def Scenario.view (r : Scenario) := IteratorSearch.view r.fixed 4

def Scenario.writes (r : Scenario) := if r.write then 4 else 0

def Scenario.before (r : Scenario) := Rule.linear.write 0 r.writes (empty 4)

def Scenario.after (r : Scenario) := r.before.after r.size

structure State where
  seen : List Datum := []
  out : List Datum := []

abbrev Memory := Heap State

def initial : Memory := ⟨[],{}⟩
def callback := 17

def load (r : Scenario) (big : Bool) (i : Nat) :=
  (atIndex big r.view r.after i).getD .undef

def invoke (big : Bool) (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  guard (arg.callback = .object callback)
  let [x,k,.object 0] := arg.args | none
  guard (k = ArrayCallback.indexValue h.extra.seen.length)
  let v ← normalize x
  return (.normal (emitted big 0),{h with extra:={h.extra with seen:=v::h.extra.seen}})

def emit (big : Bool) (h : Memory) (i : Nat) (v : V) : Option (Outcome State Unit) := do
  guard (i = h.extra.out.length)
  let .primitive x := v | none
  let .normal converted ← TypedArrayWrite.scalar big x | none
  return (.normal (),{h with extra:={h.extra with out:=converted::h.extra.out}})

def machine (r : Scenario) (big : Bool) : Plan State :=
  ⟨⟨fun _ i => some (load r big i),invoke big,emit big⟩,.map,0,callback,none,4,resultId⟩

def event (r : Scenario) (big : Bool) (i : Nat) : Event :=
  let v := load r big i
  ⟨i,.normal (some v),some ⟨.object callback,.undef,[v,ArrayCallback.indexValue i,.object 0]⟩⟩

def certify (r : Scenario) (big : Bool) (out : Trail State) : Bool :=
  decide (out.result = .normal (.object resultId) ∧ out.heap.extra.seen.reverse = r.expected ∧
    out.events = (List.range 4).map (event r big) ∧ r.expected.length = 4 ∧
    out.heap.extra.out.reverse = List.replicate 4 (value big 0))

def evaluate (r : Scenario) (big : Bool) :=
  ((machine r big).run initial).any (certify r big)

structure Execution (r : Scenario) (big : Bool) (out : Trail State) : Prop where
  run : (machine r big).run initial = some out
  trace : Traversal (machine r big) initial (machine r big).loop.begin 0 out
  result : out.result = .normal (.object resultId)
  log : out.heap.extra.seen.reverse = r.expected
  calls : out.events = (List.range 4).map (event r big)
  count : r.expected.length = 4
  destination : out.heap.extra.out.reverse = List.replicate 4 (value big 0)

variable {r : Scenario} {big : Bool} {z : Trail State}

theorem evaluated (ok : evaluate r big = true) : ∃ z, Execution r big z := by
  rw [evaluate] at ok
  cases got : (machine r big).run initial with
  | none => rw [got] at ok;cases ok
  | some z =>
    rw [got] at ok
    change certify r big z = true at ok
    rw [certify,decide_eq_true_eq] at ok
    obtain ⟨a,b,c,d,g⟩ := ok
    exact ⟨_,got,(TypedArrays.Callback.checked (q:=machine r big) (show 4 ≤ Arrays.maxLength by decide) got).1,a,b,c,d,g⟩

theorem unique (l : Execution r big z) (q : Execution r big y) : z = y :=
  Option.some.inj (l.run.symm.trans q.run)
end JsProof.Test262.TypedRABMapSpecies
