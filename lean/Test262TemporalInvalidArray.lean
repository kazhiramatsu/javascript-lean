import Test262TemporalInvalidRows

/-!
The class instance may be bound before or after the source array.
Preserve this order in the heap, and carry its identity through every
callback. The array's captured length and all visited indices come from
ordinary data-property reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal
open IntrinsicOwn (Reads)
open Assign (lengthKey)

variable {S : Type} {r : Realm} {w t : World S} {p : Program}
  {xs : List Row} {i a n : Nat}

def Built (r : Realm) (w : World S) (xs : List Row) (a : ObjectId) (t : World S) : Prop :=
  ∃ vs u o, Elements r w xs vs u ∧ Arrays.literal (some r.arrayProto) vs = some o ∧
    a = u.heap.nodes.length ∧ t = u.push o none

def Dense (w : World S) (a : ObjectId) (xs : List Row) : Prop :=
  ∀ u, w.extendsHeap u →
    Reads u.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧ Loaded u a 0 xs

theorem build (r : Realm) (w : World S) (small : xs.length ≤ Arrays.maxLength) :
    ∃ a t, Built r w xs a t ∧ Dense t a xs ∧ w.extendsHeap t := by
  obtain ⟨vs,u,elems,pres,len,decoded⟩ := elements r w xs
  let o := Arrays.build (some r.arrayProto) vs.length vs
  have bound : vs.length ≤ Arrays.maxLength := by rw [len]; exact small
  have literal : Arrays.literal (some r.arrayProto) vs = some o := by
    rw [Arrays.literal,ite_eq_left bound]
  obtain ⟨_,node,_,kept⟩ := World.push_state u o none
  refine ⟨_,_,⟨_,_,_,elems,literal,rfl,rfl⟩,?_,World.append pres kept⟩
  intro v later
  have found := (later.2 _ _ node).1
  have rows := decoded v (World.append kept later)
  constructor
  · rw [← len]
    exact IntrinsicOwn.reads (w := true) (e := false) (c := false) found rfl
  · apply rows.load
    intro j x hit
    have idx := Nat.lt_of_lt_of_le (rows.index hit) bound
    apply IntrinsicOwn.reads (w := true) (e := true) (c := true) found
    rw [Nat.zero_add,Arrays.literal_slot literal _ idx,hit]
    rfl

inductive Initialize (r : Realm) (w : World S) (p : Program) :
    ObjectId → ObjectId → World S → Prop where
  | early {i a : ObjectId} {u v : World S} : p.bindingFirst = true →
      Setup r w p.binding i u → Built r u p.rows a v → Initialize r w p i a v
  | late {i a : ObjectId} {u v : World S} : p.bindingFirst = false →
      Built r w p.rows a u → Setup r u p.binding i v → Initialize r w p i a v

theorem initializeWorld (r : Realm) (w : World S)
    (ok : prepared p.site p.binding = true) (bound : p.rows.length ≤ Arrays.maxLength) :
    ∃ i a t, Initialize r w p i a t ∧ Shared r t p.site p.binding i ∧
      Dense t a p.rows ∧ w.extendsHeap t := by
  cases early : p.bindingFirst with
  | true =>
    obtain ⟨i,u,one,shared,pres⟩ := setup r w ok
    obtain ⟨a,v,two,dense,kept⟩ := build r u bound
    exact ⟨_,_,_,.early early one two,shared.preserved kept,dense,World.append pres kept⟩
  | false =>
    obtain ⟨a,u,one,dense,pres⟩ := build r w bound
    obtain ⟨i,v,two,shared,kept⟩ := setup r u ok
    exact ⟨_,_,_,.late early one two,shared,fun _ e => dense _ (World.append kept e),
      World.append pres kept⟩

inductive ForEach (strict : Bool) (r : Realm) (p : Program) (i a : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {start index} : ForEach strict r p i a start index [] start
  | step {start mid out index x rest v} :
      Reads start.heap a (Assign.indexKey index) v → Unpack start x v →
      x.description.isSome = p.pairs →
      Assertions strict r p.site i x.arg start p.attempts mid →
      ForEach strict r p i a mid (index+1) rest out →
      ForEach strict r p i a start index (x::rest) out

theorem visit (strict : Bool) (live : Live r p.site w) (shared : Shared r w p.site p.binding i)
    (goal : p.site.goal.isSome = true)
    (calls : p.attempts.all (Attempt.admitted p.site p.binding) = true)
    (loaded : ∀ u, w.extendsHeap u → Loaded u a n xs)
    (rows : xs.all (rowOK p.site p.pairs) = true) :
    ∃ t, ForEach strict r p i a w n xs t ∧ w.extendsHeap t := by
  induction xs generalizing w n with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,rowOK,Bool.and_eq_true,decide_eq_true_eq] at rows
    obtain ⟨mid,one,kept⟩ := assertions strict goal live shared (denied rows.1.2) calls
    have later : ∀ u, mid.extendsHeap u → Loaded u a (n+1) xs := by
      intro u pres
      cases loaded u (World.append kept pres) with
      | cons _ _ tail => exact tail
    obtain ⟨t,rest,pres⟩ := ih (live.preserved kept) (shared.preserved kept) later rows.2
    cases loaded w (World.unchanged w) with
    | cons hit value _ => exact ⟨_,.step hit value rows.1.1 one rest,World.append kept pres⟩

end JsProof.Test262.TemporalInvalid
