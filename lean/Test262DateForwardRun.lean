import Test262DateForwardFields
import Test262DateValueSlot

/-!
Each call performs a fresh allocation. The result variable receives
the inherited valueOf result before the harness compares it with
SameValue. No user code can intervene between the write and read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateForward
open Objects Objects.Dates
open GeneratorMeta (V)
open DateValueSlot (Ready)

structure Row where
  arguments : List Int
  expected : Option Nat
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def expect : Option Nat → Values.Number
  | none => .nan
  | some n => .ofNat n

def Row.ok (r : Row) := decide (r.arguments.length ≤ 6) &&
  r.arguments.all small && Values.Number.nan.sameValue (expect r.expected)

def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

variable {r : DateRealm.Realm} {f : ObjectId} {w : World S}

def Returned (r : DateRealm.Realm) (f : ObjectId) (w : World S) (row : Row)
    (x : V) (t : World S) :=
  Forward w row.arguments ∧ ∃ i, DateRealm.Created r w .invalid i t ∧
    DateValueSlot.ValueRead r f t i .invalid ∧ x = Epoch.invalid.value ∧
    ∃ n, x = .primitive (.number n) ∧ n.sameValue (expect row.expected) = true

theorem returned {row : Row} (pre : Ready r f w) (ok : row.ok = true) :
    ∃ x t, Returned r f w row x t ∧ w.extendsHeap t := by
  obtain ⟨ok,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨len,safe⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,t,obj⟩ := DateRealm.create (e := .invalid) pre.active trivial
  exact ⟨_,t,⟨forwarded w (of_decide_eq_true len) safe,i,obj,
    DateValueSlot.read (pre.keep obj.extendsOld) obj.holds,rfl,.nan,rfl,test⟩,obj.extendsOld⟩

inductive Sequence (r : DateRealm.Realm) (f : ObjectId) :
    World S → V → Program → World S → V → Prop where
  | done {w : World S} : Sequence r f w x [] w x
  | next {w : World S} : Returned r f w row y t → Sequence r f t y rs u z → Sequence r f w x (row::rs) u z

theorem sequence {rs} (pre : Ready r f w) (x : V) (ok : List.all rs Row.ok = true) :
    ∃ t z, Sequence r f w x rs t z ∧ w.extendsHeap t := by
  induction rs generalizing w x with
  | nil => exact ⟨_,_,.done,World.refl _⟩
  | cons row rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨y,t,ran,old⟩ := returned pre start
    obtain ⟨u,z,more,ext⟩ := ih (pre.keep old) y rest
    exact ⟨u,z,.next ran more,World.append old ext⟩

def Verified (p : Program) :=
  p.isEmpty = false ∧ ∃ u z, Sequence DateValueSlot.realm 9
    (DateValueSlot.initial ()) .undef p u z ∧ (DateValueSlot.initial ()).extendsHeap u

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true start,sequence (DateValueSlot.ready ()) .undef rest⟩

end JsProof.Test262.DateForward
