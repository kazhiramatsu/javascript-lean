import Test262TypedRABLengthArithmetic

/-!
A single sequence of buffer resizes serves the entire roster of views.
The proof checks each physical width once per round and transports it to
each visit. Repeated widths, optional Float16 and BigInt subclasses need
no special arithmetic cases. No iteration order assumption is needed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

open ForOf.Resize (constructors)
open Resizable (resized Resize)

def every (p : Nat → Bool) := p 1 && p 2 && p 4 && p 8

theorem each {p : Nat → Bool} (ok : every p = true) (e : Element) : p e.bytes = true := by
  obtain ⟨a,eight⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,four⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp b
  cases e <;> first | exact one | exact two | exact four | exact eight

structure View where
  start : Nat
  span : Option Nat

def View.shape (v : View) (w : Nat) : Shape := ⟨v.start,v.span.map (·/w)⟩

def View.matches (v : View) (w : Nat) : Bool :=
  match v.span with
  | some n => decide (divide w n false = some (n/w))
  | none => true

def View.ready (v : View) (n : Nat) (w : Nat) : Bool :=
  v.matches w && (v.shape w).aligned w n

def Allocated (v : View) (n : Nat) (e : Element) :=
  TypedGetter.Width e ∧ InstanceWidth e ∧
  (∀ k, v.span = some k → Divided e.bytes k false (k/e.bytes)) ∧
  Created (v.shape e.bytes) e n

theorem allocated {v : View} {n e} (ok : v.ready n (Element.bytes e) = true) :
    Allocated v n e := by
  obtain ⟨agree,start⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨TypedGetter.width e,instanceWidth e,?_,created start⟩
  intro k eq
  rw [View.matches,eq] at agree
  exact divided (of_decide_eq_true agree)

def Next.eval (offset : Nat) : Next → Nat
  | .bytes k => k
  | .plusOffset k => offset+k

def roundOk (v : View) (size : Nat) (body : Body) : Bool :=
  every (fun w => runBody (v.shape w) w size body)

def RoundPassed (v : View) (enabled : Bool) (size : Nat) (body : Body) : Prop :=
  Visits (fun e => Executed (v.shape e.bytes) e size body) (constructors enabled)

theorem roundPassed {v size body} (ok : roundOk v size body = true) (enabled : Bool) :
    RoundPassed v enabled size body := by
  apply TypedArrayFamily.visits_iff.mpr
  intro e _
  exact executed (each (p:=fun w => runBody (v.shape w) w size body) ok e)

def run (v : View) (maximum : Nat) : List Round → Bool
  | [] => true
  | r::rs =>
    let size := r.size.eval v.start
    decide (size ≤ maximum) && roundOk v size r.body && run v maximum rs

inductive Steps (v : View) (enabled : Bool) : Block → List Round → Prop
  | done : Steps v enabled b []
  | step {r : Round} : Resize bufferId b (r.size.eval v.start) true (true,u) →
      RoundPassed v enabled u.size r.body → Steps v enabled u rs →
      Steps v enabled b (r::rs)

theorem steps {v : View} {b : Block} {rs : List Round} (ok : run v b.maximum rs = true)
    (enabled : Bool) : Steps v enabled b rs := by
  induction rs generalizing b with
  | nil => exact .done
  | cons r _ ih =>
    obtain ⟨a,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lim,body⟩ := Bool.and_eq_true_iff.mp a
    let size := r.size.eval v.start
    exact .step (.transferred (of_decide_eq_true lim))
      (roundPassed body enabled) (ih (b:=resized bufferId b size) rest)

def cycle (v : View) (n max : Nat) (first : Body) (rs : List Round) :=
  every (v.ready n) && roundOk v n first && run v max rs

def Cycle (v : View) (n max : Nat) (first : Body) (rs : List Round) :=
  ∀ enabled, Visits (Allocated v n) (constructors enabled) ∧
    RoundPassed v enabled n first ∧ Steps v enabled ⟨n,max,DataViews.zeros⟩ rs

theorem cycle_ok {v n max first rs} (ok : cycle v n max first rs = true) :
    Cycle v n max first rs := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨start,body⟩ := Bool.and_eq_true_iff.mp a
  intro enabled
  exact ⟨TypedArrayFamily.visits_iff.mpr (fun e _ => allocated (each start e)),
    roundPassed body enabled,steps (b:=⟨n,max,DataViews.zeros⟩) r enabled⟩
end JsProof.Test262.TypedRABLength
