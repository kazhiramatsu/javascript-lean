import ObjectTypedNatSort
import ObjectTypedSortSchedule

/-!
Relate the compact integer sort to numeric and BigInt occurrences and
arbitrary finite comparison schedules. The comparison function must
agree with the grade on every permitted operand pair, including self
comparisons and duplicates. A pure implementation can use any order
and any multiplicity of such queries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.NatSort
open Values
open Order (Allowed Query InOrder Access compareAll)
open ArraySearch (limit)

def datum (big : Bool) (n : Nat) : Datum :=
  if big then .big (.ofNat n) else .number (.ofNat n)

theorem unpack (big : Bool) (xs : List Nat) :
    (xs.map (datum big)).map Value.primitive = xs.map (scalar big) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,ih];rfl

def sign (x y : Int) : Int := if x < y then -1 else if y < x then 1 else 0

def Agrees (big : Bool) (g : Grade) (xs : List Nat) (cmp : Value → Value → Option Int) :=
  ∀ x ∈ xs, ∀ y ∈ xs,
    cmp (scalar big x) (scalar big y) = some (sign (g x) (g y))

def Queries (cmp : Value → Value → Option Int) : List Query → List Bool → Prop
  | [],[] => True
  | (x,y)::qs,b::bs => (∃ z, cmp x y = some z ∧ b = decide (z ≤ 0)) ∧ Queries cmp qs bs
  | _,_ => False

theorem direction (x y : Int) :
    ArraySort.le (.numeric x) (.numeric y) = decide (sign x y ≤ 0) := by
  change decide (x ≤ y) = _
  unfold sign
  by_cases left : x < y
  · rw [ite_eq_left left,decide_eq_true (Int.le_of_lt left)]
    rfl
  · rw [ite_eq_right left]
    by_cases right : y < x
    · rw [ite_eq_left right,decide_eq_false (Int.not_le.mpr right)]
      rfl
    · rw [ite_eq_right right,decide_eq_true (Int.le_of_not_gt right)]
      rfl

variable {big : Bool} {g : Grade} {xs : List Nat} {cmp : Value → Value → Option Int}

theorem in_list {v : Value} (inside : v ∈ (xs.map (datum big)).map Value.primitive) :
    ∃ n ∈ xs, v = scalar big n := by
  rw [unpack] at inside
  induction xs with
  | nil => cases inside
  | cons n xs ih =>
    cases inside with
    | head => exact ⟨n,.head _,rfl⟩
    | tail _ rest =>
      obtain ⟨x,h,rfl⟩ := ih rest
      exact ⟨x,.tail _ h,rfl⟩

def Scheduled (g : Grade) (cmp : Value → Value → Option Int) (big : Bool) (xs : List Nat) :=
  ∀ qs, Allowed (xs.map (datum big)) qs →
    ∃ answers, Queries cmp qs answers ∧ ∀ (S : Type) (fallback : Access S) (s : S),
      compareAll (key g) fallback s qs = some (answers,s)

theorem scheduled (bound : ∀ x ∈ xs, x ≤ limit) (proper : Agrees big g xs cmp) :
    Scheduled g cmp big xs := by
  intro qs allowed
  induction qs with
  | nil => exact ⟨[],True.intro,fun _ _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨u,v⟩ := q
    obtain ⟨x,hx,rfl⟩ := in_list (v:=u) (allowed _ (.head _)).1
    obtain ⟨y,hy,rfl⟩ := in_list (v:=v) (allowed _ (.head _)).2
    obtain ⟨answers,all,tail⟩ := ih (fun r h => allowed r (.tail _ h))
    refine ⟨decide (sign (g x) (g y) ≤ 0)::answers,⟨⟨_,proper x hx y hy,rfl⟩,all⟩,?_⟩
    intro S fallback s
    rw [compareAll,Order.check]
    dsimp only
    rw [key_at g big (bound x hx),key_at g big (bound y hy)]
    dsimp only [Option.bind,Bind.bind]
    rw [tail,direction]
    rfl

structure Sorted (big : Bool) (g : Grade) (xs ys : List Nat) (cmp : Value → Value → Option Int) : Prop where
  every : Agrees big g xs cmp
  trace : Scheduled g cmp big xs
  stable : InOrder (key g) (xs.map (datum big)) (ys.map (datum big))
  same : ys.Perm xs
  unique : ∀ result, InOrder (key g) (xs.map (datum big)) result → result = ys.map (datum big)

theorem sorted (bound : ∀ x ∈ xs, x ≤ limit) (proper : Agrees big g xs cmp) :
    Sorted big g xs (sort g xs) cmp := by
  have ordered : InOrder (key g) (xs.map (datum big)) ((sort g xs).map (datum big)) := by
    rw [InOrder,unpack,unpack]
    exact stable g big bound
  exact ⟨proper,scheduled bound proper,ordered,perm g xs,fun _ h => InOrder.unique h ordered⟩

end JsProof.Objects.TypedArrays.NatSort
