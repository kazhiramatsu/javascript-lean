import ObjectArrayFromRules
import ObjectDefineOwn
import ObjectIteratorCollect

/-!
Operations shared by simple Array.from programs. A fresh Array
admits only its validated dense-prefix writes. An ordinary result
uses descriptor validation for CreateDataPropertyOrThrow and a
throwing Set for the distinct final length assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}


open Assign (indexKey lengthKey)

def index (k : Nat) : Value := .primitive (.number (.ofNat k))

def lengthOf (hooks : Hooks S) (h : Heap S) (i : ObjectId) : Option (Outcome S Nat) := do
  let observation ← get hooks.call h i lengthKey (.object i) h.nodes.length
  observation.bind fun v t => do
    match v with
    | .primitive .undef | .primitive .null => return (.normal 0,t)
    | .primitive (.number x) => return (.normal (ArraySearch.toLength (ArraySearch.truncate x)),t)
    | _ => none

def ordinaryDefine (h : Heap S) (target k : Nat) (v : Value) : Option (Outcome S Unit) := do
  let o ← h.node target
  match Properties.define o (indexKey k) (.full (.fresh v)) with
  | none => return (.typeError,h)
  | some updated => return (.normal (),h.setNode target updated)

def ordinaryLength (hooks : Hooks S) (h : Heap S) (target n : Nat) : Option (Outcome S Unit) := do
  let out ← strictSet hooks.call h target lengthKey (index n) (.object target) h.nodes.length
  return Outcome.map (fun _ => ()) out

def args : Option Nat → List Value
  | none => []
  | some n => [index n]

def arrayTarget (proto : ObjectId) (h : Heap S) (size : Option Nat) :
    Option (Outcome S ObjectId) := do
  guard (decide (size.getD 0 ≤ Arrays.maxLength))
  let (id,t) := h.allocate (Arrays.build (some proto) (size.getD 0) [])
  return (.normal id,t)

def arrayDefine (h : Heap S) (id k : Nat) (x : Value) : Option (Outcome S Unit) := do
  let o ← h.node id
  let (len,true) ← Arrays.lengthOf o | none
  guard (o.extensible && (o.own (indexKey k)).isNone && decide (k < Arrays.maxLength))
  let t ← Arrays.defineSlot o len true (indexKey k) (.fresh x)
  return (.normal (),h.setNode id t)

def arrayLength (h : Heap S) (id n : Nat) : Option (Outcome S Unit) := do
  return (.normal (),← Collect.finish h id n)

variable {h t : Heap S} {i k n : Nat} {o : Object} {v : Value} {hooks : Hooks S}

theorem measured (got : Get hooks.call h i lengthKey (.object i) h.nodes.length (.normal (index n),t))
    (small : n ≤ ArraySearch.limit) : lengthOf hooks h i = some (.normal n,t) := by
  rw [lengthOf,get_iff.mp got]
  change some ((.normal (ArraySearch.toLength (ArraySearch.truncate (.ofNat n))) : Completion Nat),t) = _
  have bound := Nat.le_trans small (show ArraySearch.limit ≤ 2^53 from by decide)
  rw [ArraySearch.trunc_nat bound,ArraySearch.toLength,Nat.min_eq_left small]

theorem unavailable (found : h.node i = some o)
    (bad : ¬ ∃ after, Properties.Applied o (indexKey k) (.full (.fresh v)) after) :
    ordinaryDefine h i k v = some (.typeError,h) := by
  rw [ordinaryDefine]
  refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
  rw [Properties.rejected_iff.mpr bad];rfl

theorem installed (found : h.node i = some o)
    (ok : ordinaryDefine h i k v = some (.normal (),t)) :
    ∃ after, Properties.Applied o (indexKey k) (.full (.fresh v)) after ∧
      t = h.setNode i after ∧ t.node i = some after := by
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases Option.some.inj (hit.symm.trans found)
  cases outcome : Properties.define o (indexKey k) (.full (.fresh v)) <;>
    rw [outcome] at rest <;> cases rest
  exact ⟨_,Properties.define_iff.mp outcome,rfl,Heap.node_setNode found _⟩

theorem strict_length {out} (ok : ordinaryLength hooks h i n = some out) :
    ∃ w, Set hooks.call h i lengthKey (index n) (.object i) h.nodes.length w ∧
      Outcome.map (fun _ => ()) (strictResult (index n) w) = out := by
  obtain ⟨u,got,eq⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,did,done⟩ := Assign.map_some got
  cases done;cases eq
  exact ⟨_,set_iff.mpr did,rfl⟩

theorem array_built {proto size out} (ok : arrayTarget proto h size = some out) :
    let a := Arrays.build (some proto) (size.getD 0) []
    Arrays.Constructs (some proto) (args size) (some a) ∧
      out = (.normal (h.allocate a).1,(h.allocate a).2) := by
  obtain ⟨_,admit,eq⟩ := Assign.bind_some_iff.mp ok
  have small : size.getD 0 ≤ Arrays.maxLength := by
    unfold guard at admit
    split at admit
    next yes => exact of_decide_eq_true yes
    · cases admit
  cases eq
  cases size with
  | none => exact ⟨Arrays.construct_iff.mp (Arrays.construct_empty _),rfl⟩
  | some n => exact ⟨.length (Arrays.asLength_natural small),rfl⟩

end ArrayFrom

end JsProof.Objects.Iteration
