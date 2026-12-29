import ObjectTemporalObservedValidation

/-!
The triangular loop visits precisely the pairs with smallestIdx less
than largestIdx. Both names must be legal in the family. The failure
is the joint rank check, never an unknown spelling or a disallowed unit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.UnitOrder
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Options (Group)
open Observed (rank)

def group : Family → Option Group
  | .date => some .dates
  | .yearMonth => some .months
  | .time | .instant => some .times
  | .dateTime | .zonedDateTime => some .all
  | _ => none

theorem order {f g} (ok : group f = some g) :
    Options.readOrder .difference f = some (Options.diff g) := by
  cases f <;> cases ok <;> rfl

def accepted (g : Group) (s : Text) : Option Measure := do
  let u ← Options.unitName s
  guard (g.contains u)
  return u

theorem recognized {g s u} (ok : accepted g s = some u) :
    Options.unitName s = some u ∧ g.contains u = true := by
  unfold accepted at ok
  obtain ⟨a,eq,h⟩ := Assign.bind_some_iff.mp ok
  cases test : g.contains a <;> rw [test] at h <;> cases h
  exact ⟨eq,test⟩

def inverted (g : Group) (small large : Text) : Bool :=
  match accepted g small, accepted g large with
  | some u,some v => decide (rank u < rank v)
  | _,_ => false

structure Rejected (g : Group) (small large : Text) (u v : Measure) : Prop where
  largest : Options.unitName large = some v
  smallest : Options.unitName small = some u
  validLarge : g.contains v = true
  validSmall : g.contains u = true
  inverted : rank u < rank v

theorem rejects {g small large} (ok : inverted g small large = true) :
    ∃ u v, Rejected g small large u v := by
  unfold inverted at ok
  cases a : accepted g small <;> rw [a] at ok
  · cases ok
  cases b : accepted g large <;> rw [b] at ok
  · cases ok
  exact ⟨_,_,(recognized b).1,(recognized a).1,(recognized b).2,(recognized a).2,of_decide_eq_true ok⟩

def ordered (g : Group) : List Text → Bool
  | [] => true
  | s::ss => ss.all (inverted g s) && ordered g ss

def lookup : List Text → Nat → Option Text
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => lookup xs i

theorem later {g : Group} {s : Text} {ss : List Text} {i : Nat}
    (ok : ss.all (inverted g s) = true) (within : i < ss.length) :
    ∃ t, lookup ss i = some t ∧ inverted g s t = true := by
  induction ss generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ within)
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ⟨t,rfl,ok.1⟩
    | succ i => exact ih ok.2 (Nat.lt_of_succ_lt_succ within)

theorem pairs {g : Group} {ss : List Text} {i j : Nat}
    (ok : ordered g ss = true) (lt : i < j) (within : j < ss.length) :
    ∃ s t, lookup ss i = some s ∧ lookup ss j = some t ∧ inverted g s t = true := by
  induction ss generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ within)
  | cons s ss ih =>
    rw [ordered,Bool.and_eq_true] at ok
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j =>
      have h := Nat.lt_of_succ_lt_succ within
      cases i with
      | zero =>
        obtain ⟨t,p,bad⟩ := later ok.1 h
        exact ⟨s,t,rfl,p,bad⟩
      | succ i => exact ih ok.2 (Nat.lt_of_succ_lt_succ lt) h

/-- Pairs of array indices in loop order, largestUnit first. The
zero-width first row contributes no tests. -/
def row (l : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | s+1 => row l s ++ [(l,s)]

def indices : Nat → List (Nat × Nat)
  | 0 => []
  | l+1 => indices l ++ row l l

theorem in_row {n l i s} : (l,s) ∈ row i n ↔ l = i ∧ s < n := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h.2)
  | succ n ih =>
    rw [row,List.mem_append,List.mem_singleton,ih,Prod.mk.injEq,Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨a,.inl b⟩
      · exact ⟨a,.inr b⟩
    · rintro ⟨a,b|b⟩
      · exact .inl ⟨a,b⟩
      · exact .inr ⟨a,b⟩

theorem visits {n l s} : (l,s) ∈ indices n ↔ s < l ∧ l < n := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h.2)
  | succ n ih =>
    rw [indices,List.mem_append,ih,in_row,Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (⟨a,b⟩|⟨rfl,b⟩)
      · exact ⟨a,.inl b⟩
      · exact ⟨b,.inr rfl⟩
    · rintro ⟨a,b|rfl⟩
      · exact .inl ⟨a,b⟩
      · exact .inr ⟨rfl,a⟩

def Test (g : Group) (ss : List Text) (p : Nat × Nat) :=
  ∃ s l u v, lookup ss p.1 = some l ∧ lookup ss p.2 = some s ∧ Rejected g s l u v

theorem each {ss g} (ok : ordered g ss = true) {p : Nat × Nat}
    (seen : p ∈ indices ss.length) : Test g ss p := by
  obtain ⟨l,s⟩ := p
  obtain ⟨lt,b⟩ := visits.mp seen
  obtain ⟨small,large,first,second,step⟩ := pairs ok lt b
  obtain ⟨u,v,bad⟩ := rejects step
  exact ⟨small,large,u,v,second,first,bad⟩

end JsProof.Objects.Temporal.UnitOrder
