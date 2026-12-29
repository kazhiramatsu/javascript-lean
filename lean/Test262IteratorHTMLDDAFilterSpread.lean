import Test262IteratorHTMLDDAFilterRead
import ObjectIteratorShiftLoop

/-! Array literals and spread allocate a fresh destination first.
Evaluate each literal element or request each iterator value, and
define the corresponding property before requesting the next value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorHTMLDDAFilter
open Objects Iteration
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory valuesFn arrayProto)
open IteratorPlan (hidden)
open IteratorForeign (access Read read)
open IteratorHTMLDDA (Atom eval Evaluates evaluated literal Literal allocated)
open IteratorPass (layout)
open IteratorResult (doneKey valueKey)
open IteratorStream (iteratorKey)
open Keyed.Constructor (nextKey)

def shiftFn := IteratorHTMLDDA.initial.nodes.length

def initial : Memory :=
  let obj := (IteratorTrace.arrayObject.put (key "values") (hidden valuesFn)).put
    Shift.shiftKey (hidden shiftFn)
  ((IteratorHTMLDDA.initial.setNode arrayProto obj).allocate IteratorShape.ordinaryFunction).2

def elements (i : ObjectId) (n : Nat) (h : Memory) : List Atom → Option Memory
  | [] => some h
  | a::as => do
    let (v,t) ← eval [] h a
    elements i (n+1) (← Collect.put t i n v) as

def Wrote (h : Memory) (i n : Nat) (v : V) (t : Memory) :=
  Collect.put h i n v = some t ∧ ∃ obj, t.node i = some obj ∧
    obj.own (Assign.indexKey n) = some (.fresh v) ∧
    Arrays.lengthOf obj = some (n+1,true) ∧ t.extra = h.extra

inductive Elements (i : ObjectId) : Nat → Memory → List Atom → Memory → Prop where
  | done : Elements i n h [] h
  | add : Evaluates [] h a v t → Wrote t i n v u → Elements i (n+1) u as z →
      Elements i n h (a::as) z

theorem defined {i n h xs z} (ok : elements i n h xs = some z) : Elements i n h xs z := by
  induction xs generalizing n h with
  | nil => cases ok; exact .done
  | cons a as ih =>
    rw [elements] at ok
    obtain ⟨⟨_,_⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,put,tail⟩ := Assign.bind_some_iff.mp rest
    exact .add (evaluated got) ⟨put,Collect.written put⟩ (ih tail)

def create (h : Memory) (xs : List Atom) : Option (ObjectId × Memory) := do
  let (i,t) ← literal h []
  return (i,← elements i 0 t xs)

def Created (h : Memory) (xs : List Atom) (i : ObjectId) (u : Memory) :=
  ∃ t, Literal h [] i t ∧ Elements i 0 t xs u

theorem created {h xs i u} (ok : create h xs = some (i,u)) : Created h xs i u := by
  unfold create at ok
  obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,put,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨_,allocated made,defined put⟩

def copy (dest : ObjectId) : Nat → Nat → Indexed.World Cell → Option Memory
  | 0,_,_ => none
  | fuel+1,n,w => do
    let (j,t) ← Indexed.next (Indexed.plain layout) w
    let .primitive (.flag done) ← Indexed.read t.heap j doneKey | none
    if done then return t.heap
    let item ← Indexed.read t.heap j valueKey
    let h ← Collect.put t.heap dest n item
    copy dest fuel (n+1) {t with heap := h}

inductive Copied (dest : ObjectId) : Nat → Indexed.World Cell → Memory → Prop where
  | stop : Indexed.Step (Indexed.plain layout) w (j,t) →
      Read t.heap j doneKey (.primitive (.flag true)) → Copied dest n w t.heap
  | more : Indexed.Step (Indexed.plain layout) w (j,t) →
      Read t.heap j doneKey (.primitive (.flag false)) → Read t.heap j valueKey v →
      Wrote t.heap dest n v u → Copied dest (n+1) {t with heap := u} z → Copied dest n w z

theorem copied {dest fuel n w z} (ok : copy dest fuel n w = some z) :
    Copied dest n w z := by
  induction fuel generalizing n w with
  | zero => cases ok
  | succ fuel ih =>
    rw [copy] at ok
    obtain ⟨⟨_,_⟩,moved,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | primitive p =>
      cases p with
      | flag done =>
        cases done with
        | true =>
          cases rest
          exact .stop (Indexed.step_iff.mp moved) (Indexed.get_data got)
        | false =>
          obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨_,put,tail⟩ := Assign.bind_some_iff.mp rest
          exact .more (Indexed.step_iff.mp moved) (Indexed.get_data got)
            (Indexed.get_data hit) ⟨put,Collect.written put⟩ (ih tail)
      | _ => cases rest
    | _ => cases rest

def spread (h : Memory) (src : ObjectId) : Option (ObjectId × Memory) := do
  let (dest,t) ← literal h []
  guard (decide (src ≠ dest))
  guard (access t src iteratorKey (.object valuesFn))
  let (j,u) := t.allocate {prototype := some IteratorStream.listProto}
  guard (access u j nextKey (.object IteratorStream.arrayNext))
  return (dest,← copy dest 11 0 (Indexed.start u src .value))

def Spread (h : Memory) (src dest : ObjectId) (z : Memory) := ∃ t j u,
  Literal h [] dest t ∧ src ≠ dest ∧ Read t src iteratorKey (.object valuesFn) ∧
  t.allocate {prototype := some IteratorStream.listProto} = (j,u) ∧
  Read u j nextKey (.object IteratorStream.arrayNext) ∧ Copied dest 0 (Indexed.start u src .value) z

theorem spread_ok {h src dest z} (ok : spread h src = some (dest,z)) :
    Spread h src dest z := by
  unfold spread at ok
  obtain ⟨⟨_,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,apart,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,iter,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,run,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨t,_,_,allocated made,of_decide_eq_true (guarded apart),read (guarded iter),
    rfl,read (guarded method),copied run⟩

end JsProof.Test262.IteratorHTMLDDAFilter
