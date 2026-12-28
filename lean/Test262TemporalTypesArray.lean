import Test262TemporalInvalid
import ObjectTemporalOptionInput

/-!
A dense literal stores primitives, including the original symbols.
Prove that an ordinary pull reads the live length and the exact value
at the current index, even after an arbitrary heap extension.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {a i n : Nat} {vs : List V}
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

def Available (w : World S) (a n i : Nat) (vs : List V) :=
  i + vs.length = n ∧ ∀ t, w.extendsHeap t →
    Reads t.heap a lengthKey (.primitive (.number (.ofNat n))) ∧
    ∀ j v, Arrays.slot (vs.map some) j = some v → Reads t.heap a (indexKey (i+j)) v

theorem Available.later (items : Available w a n i vs) (e : w.extendsHeap t) :
    Available t a n i vs := ⟨items.1,fun _ f => items.2 _ (World.append e f)⟩

theorem Available.next {x} (items : Available w a n i (x::vs)) (e : w.extendsHeap t) :
    Available t a n (i+1) vs := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_right_comm]; exact items.1
  intro v ev
  obtain ⟨len,access⟩ := items.2 v (World.append e ev)
  refine ⟨len,?_⟩
  intro j y hit
  rw [Nat.add_right_comm, Nat.add_assoc]
  exact access (j+1) y hit

theorem index {j v} (hit : Arrays.slot (vs.map some) j = some v) : j < vs.length := by
  induction vs generalizing j with
  | nil => cases hit
  | cons _ _ ih =>
    cases j with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih hit)

def Literal (r : Realm) (w : World S) (vs : List V) (a : ObjectId) (t : World S) :=
  ∃ o, Arrays.literal (some r.arrayProto) (vs.map some) = some o ∧
    a = w.heap.nodes.length ∧ t = w.push o none

theorem literal (r : Realm) (w : World S) (small : vs.length ≤ Arrays.maxLength) :
    ∃ a t, Literal r w vs a t ∧ Available t a vs.length 0 vs ∧ w.extendsHeap t := by
  let o := Arrays.build (some r.arrayProto) vs.length (vs.map some)
  have ok : Arrays.literal (some r.arrayProto) (vs.map some) = some o := by
    rw [Arrays.literal,List.length_map,ite_eq_left small]
  obtain ⟨_,node,_,pres⟩ := World.push_state w o none
  refine ⟨_,_,⟨o,ok,rfl,rfl⟩,⟨Nat.zero_add _,?_⟩,pres⟩
  intro t later
  have seen := (later.2 _ _ node).1
  constructor
  · exact IntrinsicOwn.reads (w := true) (e := false) (c := false) seen rfl
  intro j y hit
  apply IntrinsicOwn.reads (w := true) (e := true) (c := true) seen
  rw [Nat.zero_add,Arrays.literal_slot ok j (Nat.lt_of_lt_of_le (index hit) small),hit]
  rfl

abbrev Action (S : Type) := V → World S → World S → Prop

inductive Walk (step : Action S) (a n : Nat) : World S → Nat → List V → World S → Prop where
  | done {v} : Reads v.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walk step a n v n [] v
  | more {start mid final pos x xs} :
      Reads start.heap a lengthKey (.primitive (.number (.ofNat n))) → pos < n →
      Reads start.heap a (indexKey pos) x → step x start mid →
      Walk step a n mid (pos+1) xs final → Walk step a n start pos (x::xs) final

theorem walk (step : Action S) (test : V → Bool) (items : Available w a n i vs)
    (run : ∀ x v, w.extendsHeap v → test x = true → ∃ t, step x v t ∧ v.extendsHeap t)
    (good : vs.all test = true) :
    ∃ t, Walk step a n w i vs t ∧ w.extendsHeap t := by
  induction vs generalizing i w with
  | nil =>
    have done : i = n := items.1
    rw [done]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
    obtain ⟨u,first,wu⟩ := run x w (World.unchanged _) good.1
    obtain ⟨t,rest,ut⟩ := ih (items.next wu) (fun y v e => run y v (World.append wu e)) good.2
    have lt : i < n := by
      have h : i + (xs.length+1) = n := items.1
      rw [← h,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have hit := get 0 x rfl
    exact ⟨_,.more len lt hit first rest,World.append wu ut⟩

end JsProof.Test262.TemporalTypes
