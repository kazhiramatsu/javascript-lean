import Test262SmTypedEndSteps

/-!
The loop receives both inner globals, and each allocation returns a three-element tuple. Array binding and assignment stop at their last binding. IteratorClose then looks up the absent return method without making a further next call. Handles are local to the tuple projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open SmSuperSpread (array array_iff method method_iff symbol)
open SmTypedLoop (Literal Completed Visits)
open IteratorResult (valueKey doneKey)

def traverse := SmTypedLoop.traversal

def readAll (src : ObjectId) : List V → Indexed.World Unit → Bool
  | [],w => decide (Indexed.read w.heap src (key "return") = some .undef)
  | v::vs,w =>
    match Indexed.next traverse w with
    | none => false
    | some (j,t) => decide (Indexed.read t.heap j doneKey = some (flag false)) &&
      decide (Indexed.read t.heap j valueKey = some v) && readAll src vs t

inductive Destructure (src : ObjectId) : List V → Indexed.World Unit → Prop where
  | close : Indexed.read w.heap src (key "return") = some .undef → Destructure src [] w
  | bind : Indexed.Step traverse w (i,t) → Indexed.read t.heap i doneKey = some (flag false) →
      Indexed.read t.heap i valueKey = some x → Destructure src xs t → Destructure src (x::xs) w

theorem destructured (ok : readAll i xs w = true) : Destructure i xs w := by
  induction xs generalizing w with
  | nil => exact .close (of_decide_eq_true ok)
  | cons x xs ih =>
    rw [readAll] at ok
    cases h : Indexed.next traverse w with
    | none => rw [h] at ok;cases ok
    | some step =>
      obtain ⟨j,t⟩ := step
      rw [h] at ok
      obtain ⟨⟨live,value⟩,tail⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left
        (Bool.and_eq_true_iff.mp)
      exact .bind (Indexed.step_iff.mp h) (of_decide_eq_true live)
        (of_decide_eq_true value) (ih tail)

def bind (xs : List V) : Option Unit := do
  let (i,h) ← array SmSuperSpread.initial xs
  guard (method h i symbol 5)
  guard (method (h.allocate SmSuperSpread.iterator).2 h.nodes.length (key "next") 7)
  guard (readAll h.nodes.length xs (SmSuperSpread.start h i))

def Bound (xs : List V) :=
  ∃ i h, SmSuperSpread.Allocated SmSuperSpread.initial xs i h ∧
    Indexed.read h i symbol = some (.object 5) ∧
    Indexed.read (h.allocate SmSuperSpread.iterator).2 h.nodes.length (key "next") =
      some (.object 7) ∧
    Destructure h.nodes.length xs (SmSuperSpread.start h i)

theorem bound (ok : bind xs = some ()) : Bound xs := by
  obtain ⟨⟨i,h⟩,arr,ok⟩ := unpack ok
  obtain ⟨_,value,ok⟩ := unpack ok
  obtain ⟨_,next,ok⟩ := unpack ok
  exact ⟨_,_,array_iff.mp arr,method_iff.mp (guarded value),
    method_iff.mp (guarded next),destructured (guarded ok)⟩

structure Route where
  arrayOther : Bool
  bufferOther : Bool
  deriving Lean.ToExpr, DecidableEq

def here := Value.object 80
def there := Value.object 81
def realm (foreign : Bool) := if foreign then there else here
def Route.fields (r : Route) := [realm r.arrayOther,realm r.bufferOther]
def routes : List Route := [⟨false,false⟩,⟨false,true⟩,⟨true,true⟩,⟨true,false⟩]
def Route.value (r : Route) :=
  Value.object (if r.arrayOther then if r.bufferOther then 84 else 85
                else if r.bufferOther then 83 else 82)

def assignment := [target,.object bufferId,.object cursor.id]

theorem pair_bound (r : Route) : Bound r.fields := by
  apply bound
  cases r with
  | mk a b => cases a <;> cases b <;> rfl

theorem all_routes (a b : Bool) : Route.mk a b ∈ routes := by
  cases a <;> cases b <;> decide

theorem separate : here ≠ there ∧ (routes.map Route.value).Nodup ∧ assignment.Nodup := by
  decide

theorem destructuring : Bound assignment :=
  bound (by kernel_rfl)

theorem literal : Literal (routes.map Route.value) :=
  SmTypedLoop.drain_iff.mp (by kernel_rfl)

end JsProof.Test262.SmTypedEnd
