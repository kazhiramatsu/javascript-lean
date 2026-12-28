import Test262TypedRABCallbackTarget

/-!
Interpret assert, assert.sameValue and ToNumbers as separate observations.
For successful paths require one invocation for each position and the final
log after the resize. Reconstruct the filtered or mapped result independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)
open IteratorResizeCallback (Physical physical concrete phase handle callbackId)
open TypedArrays.Callback (Plan Traversal)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayIndex (Filled exactCell)
open TypedArrays.Species (Produced)
open ForOf.Resize (scalar conversion)

def assertion (op : Method) (v : V) : Expected → Prop
  | .ignore => True
  | .value x => v = .primitive x
  | .truth false => v = .primitive (.flag true)
  | .truth true => ArrayCallback.truth v = false
  | .empty => op = .filter ∧ v = .object sink

def accepts (op : Method) (v : V) : Expected → Bool
  | .ignore => true
  | .value x => decide (v = .primitive x)
  | .truth false => decide (v = .primitive (.flag true))
  | .truth true => decide (ArrayCallback.truth v = false)
  | .empty => decide (op = .filter ∧ v = .object sink)

theorem assertion_iff {op v x} : accepts op v x = true ↔ assertion op v x := by
  cases x with
  | ignore => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | truth b => cases b <;> rw [accepts,assertion,decide_eq_true_eq]
  | value | empty => rw [accepts,assertion,decide_eq_true_eq]

def count (c : Case) := if c.method = .map then c.length else 0

def certify (c : Case) (big : Bool) (z : Trail State) : Bool :=
  match z.result with
  | .normal v => accepts c.method v c.result &&
    (decide (z.heap.extra.source.resized = true ∧
      z.heap.extra.source.logRev.reverse = c.values ∧
      z.events.length = c.length ∧ c.values.length = c.length ∧
      z.heap.extra.output.reverse.length = count c) &&
      z.heap.extra.output.reverse.all (small big))
  | _ => false

def evaluate (c : Case) (big : Bool) := (run c big).any (certify c big)

structure Verified (c : Case) (big : Bool) (z : Trail State) : Prop where
  execution : run c big = some z
  trace : Traversal (machine c big) initial (machine c big).loop.begin 0 z
  values : z.heap.extra.source.logRev.reverse = c.values
  resized : z.heap.extra.source.resized = true
  allIndices : z.events.length = c.length ∧ c.values.length = c.length
  cells : z.heap.extra.output.reverse.length = count c
  scalars : z.heap.extra.output.reverse.all (small big) = true
  result : ∃ v, z.result = .normal v ∧ assertion c.method v c.result

variable {c : Case} {big : Bool} {z t : Trail State}

theorem unique (x : Verified c big z) (y : Verified c big t) : z = t :=
  Option.some.inj (x.execution.symm.trans y.execution)

theorem evaluate_iff : evaluate c big = true ↔ ∃ z, Verified c big z := by
  rw [evaluate]
  constructor
  · intro ok
    cases hit : run c big with
    | none => rw [hit] at ok;cases ok
    | some z =>
      rw [hit] at ok
      change certify c big z = true at ok
      rw [certify] at ok
      cases result : z.result with
      | typeError | throwValue => rw [result] at ok;cases ok
      | normal v =>
        rw [result] at ok
        obtain ⟨claim,other⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨data,output⟩ := Bool.and_eq_true_iff.mp other
        obtain ⟨changed,values,positions,entries,write⟩ := of_decide_eq_true data
        exact ⟨z,hit,(start hit).1,values,changed,⟨positions,entries⟩,write,output,
          v,result,assertion_iff.mp claim⟩
  · rintro ⟨z,ok⟩
    obtain ⟨v,result,claim⟩ := ok.result
    rw [ok.execution]
    change certify c big z = true
    rw [certify,result]
    exact Bool.and_eq_true_iff.mpr ⟨assertion_iff.mpr claim,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ok.resized,ok.values,
        ok.allIndices.1,ok.allIndices.2,ok.cells⟩,ok.scalars⟩⟩

-- For map the abstract emit hook checks every destination index and
-- primitive conversion. The byte writes can then be replayed in order
-- without aliasing any of the source reads or the callback's effects.
structure Execution (c : Case) (e : Element) (le : Bool) (before after : Block)
    (derived : Bool) (z : Trail State) : Prop where
  validatedEntry : (c.view.region.record e before).length = some c.length ∧
    validated (c.view.region.record e before) = .normal (c.view.region.record e before)
  mapBefore : c.method = .map → Creates (c.view.region.record e before) c.length derived
  steps : Verified c (format e).big z
  data : Physical c e le before after
  positions : ∀ event ∈ z.events, ∃ h pos progress, pos < c.length ∧
    let q := machine c (format e).big
    event = q.event progress (q.index pos)
      ((concrete c.view.region e le (phase before after (project h)) (q.index pos)).getD .undef)
  receiver : c.handler.answer = .typedZero →
    ∀ cell, IteratorResizeCallback.zeroOf e derived =
      some (c.handler.answer.value (format e).big cell)
  filteredAfter : c.method = .filter →
    Creates (c.view.region.record e (phase before after (project z.heap))) 0 derived
  emptyLength : c.result = .empty → (fresh e 0).length = some 0
  mapped : c.method = .map → Stored e le c.length z.heap.extra.output.reverse

theorem execute {e : Element} {le before after} (valid : c.view.region.endPos ≤ 4)
    (ok : Verified c (format e).big z) (bytes : Physical c e le before after)
    (derived : Bool) : Execution c e le before after derived z := by
  refine ⟨validates bytes valid,fun _ => creates _ _ _,ok,bytes,
    fun _ mem => visited bytes ok.execution mem,?_,fun _ => creates _ _ _,
    fun _ => fresh_length _ _,?_⟩
  · intro eq cell
    rw [eq]
    exact IteratorResizeCallback.typed_zero e derived cell
  · intro eq
    apply stored le ok.scalars
    rw [ok.cells,count,ite_eq_left eq]
end JsProof.Test262.TypedRABCallback
