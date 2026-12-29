import Test262DateRelativeClock

/-!
A checked row ties the expected literal to a calendar result through
MakeFullYear, MakeDay, MakeTime, UTC and TimeClip. It also records both
prototype lookups for that very allocation, in helper evaluation order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateRelative
open Objects Objects.Dates
open DateValueSlot (Ready)

structure Row where
  parts : Parts
  expected : Int
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def Row.ok (a : Row) := exact a.expected &&
  decide ((Dates.Input.fields a.parts).eval = some (.finite a.expected))
def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

def Checked (r : DateRealm.Realm) (f : ObjectId) (w : World S) (a : Row) (t : World S) :=
  ∃ n i, Construct (.fields a.parts) (.finite n) ∧ DateRealm.Created r w (.finite n) i t ∧
    Returned r f t i n a.expected

variable {r : DateRealm.Realm} {f : ObjectId} {w : World S}

theorem checked (pre : Ready r f w) {a : Row} (ok : a.ok = true) :
    ∃ t, Checked r f w a t ∧ w.extendsHeap t := by
  obtain ⟨small,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨made,valid⟩ := construct (of_decide_eq_true hit)
  obtain ⟨i,t,obj⟩ := DateRealm.create pre.active valid
  exact ⟨t,⟨_,i,made,obj,returned (pre.keep obj.extendsOld) obj.holds small rfl⟩,obj.extendsOld⟩

inductive Sequence (r : DateRealm.Realm) (f : ObjectId) : World S → Program → World S → Prop where
  | done {a} : Sequence r f a [] a
  | next {a} : Checked r f a row b → Sequence r f b rs c → Sequence r f a (row::rs) c

theorem sequence {rs} (pre : Ready r f w) (ok : List.all rs Row.ok = true) :
    ∃ t, Sequence r f w rs t ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨_,.done,World.refl _⟩
  | cons row rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨start,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,ran,old⟩ := checked pre start
    obtain ⟨u,more,ext⟩ := ih (pre.keep old) tail
    exact ⟨u,.next ran more,World.append old ext⟩

def Verified (p : Program) : Prop :=
  p.isEmpty = false ∧ ∃ u, Sequence DateValueSlot.realm 9 (DateValueSlot.initial ()) p u ∧
    (DateValueSlot.initial ()).extendsHeap u

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨start,tail⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true start,sequence (DateValueSlot.ready ()) tail⟩

end JsProof.Test262.DateRelative
