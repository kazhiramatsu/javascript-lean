import ObjectArraySort
import ObjectArrayDenseTrace

/-!
A writeback to an existing, dense, writable array. The object
identity and length descriptor are preserved. Every assignment uses
the ordinary Set rules on an existing writable data property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Dense
open Values

open Assign (indexKey lengthKey)
open Arrays (maxLength lengthDesc)
open ArrayCallback.Dense (base buffer)

variable {S : Type} {h t : Heap S} {i k n : Nat}

def put (call : Calls S) (h : Heap S) (i : Nat) (key : Key) (v : Value) :=
  (strictSet call h i key v (.object i) 1).map (Outcome.map fun _ => ())

def edits (call : Calls S) : ArrayEdit.Ops S where
  base := base call
  put := put call
  allocate _ _ _ := none
  create _ _ _ _ := none
  erase _ _ _ := none

def actions (call : Calls S) : ArrayRange.Ops S where
  edit := edits call
  fresh _ _ := none
  rangeError h := (.undef,h)

def field (h : Heap S) (i k : Nat) := (h.node i).bind fun o => o.own (indexKey k)

def Shape (h : Heap S) (i n : Nat) :=
  n ≤ maxLength ∧ ∃ o, h.node i = some o ∧
    o.own lengthKey = some (lengthDesc n true) ∧
    ∀ j, j < n → ∃ x, o.own (indexKey j) = some (.fresh x)

theorem dense_slot {xs : List Value} {k} (ok : k < xs.length) :
    ∃ x, Arrays.slot (xs.map some) k = some x := by
  induction xs generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ ok)
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨x,rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ ok)

theorem initial {proto : Option ObjectId} {xs : List Value}
    (node : h.node i = some (buffer proto xs)) (small : xs.length ≤ maxLength) :
    Shape h i xs.length := by
  refine ⟨small,_,node,rfl,?_⟩
  intro j bound
  obtain ⟨x,eq⟩ := dense_slot bound
  have fits : (xs.map some).length ≤ maxLength := by rw [List.length_map];exact small
  refine ⟨x,?_⟩
  rw [buffer,Arrays.build_slot _ _ fits (Nat.lt_of_lt_of_le bound small),eq]
  rfl

def Framed (h t : Heap S) (i : Nat) :=
  (∀ j, j ≠ i → t.node j = h.node j) ∧
  ∀ o, h.node i = some o → ∃ q, t.node i = some q ∧ q.prototype = o.prototype ∧
    ∀ k, k.arrayIndex = none → q.own k = o.own k

theorem Framed.id : Framed h h i :=
  ⟨fun _ _ => rfl,fun o hit => ⟨o,hit,rfl,fun _ _ => rfl⟩⟩

theorem Framed.trans {u : Heap S} (a : Framed h t i) (b : Framed t u i) : Framed h u i := by
  refine ⟨fun j ne => (b.1 j ne).trans (a.1 j ne),?_⟩
  intro o hit
  obtain ⟨p,seen,proto,left⟩ := a.2 o hit
  obtain ⟨q,present,link,right⟩ := b.2 p seen
  exact ⟨q,present,link.trans proto,fun k non => (right k non).trans (left k non)⟩

theorem update (call : Calls S) (shape : Shape h i n) (bound : k < n) (v : Value) :
    ∃ t, put call h i (indexKey k) v = some (.normal (),t) ∧ Shape t i n ∧
      Framed h t i ∧ field t i k = some (.fresh v) ∧
      ∀ j, j < n → j ≠ k → field t i j = field h i j := by
  obtain ⟨small,o,node,len,slots⟩ := shape
  obtain ⟨x,hit⟩ := slots k bound
  have within := Nat.lt_of_lt_of_le bound small
  let q := o.put (indexKey k) (.fresh v)
  let t := h.setNode i q
  have written : Set call h i (indexKey k) v (.object i) 1 (.normal true,t) :=
    ⟨_,.own node hit,.data (.replace node hit)⟩
  have found : t.node i = some q := Heap.node_setNode node q
  have kept {j : Nat} (lt : j < n) (ne : j ≠ k) :
      q.own (indexKey j) = o.own (indexKey j) :=
    o.own_put_other (fun eq => ne (Arrays.indexKey_injective
      (Nat.lt_of_lt_of_le lt small) within eq)) _
  refine ⟨t,?_,⟨small,q,found,?_,?_⟩,?_,?_,?_⟩
  · rw [put,strictSet,set_iff.mp written];rfl
  · exact (o.own_put_other (Ne.symm (Arrays.indexKey_not_length within)) _).trans len
  · intro j lt
    by_cases eq : j = k
    · subst j;exact ⟨v,o.own_put ..⟩
    · rw [kept lt eq];exact slots j lt
  · refine ⟨fun _ ne => h.node_setNode_other ne q,?_⟩
    intro item current
    cases Option.some.inj (node.symm.trans current)
    refine ⟨q,found,rfl,?_⟩
    intro k' named
    apply o.own_put_other
    intro same
    rw [same,Arrays.indexKey_parses within] at named
    cases named
  · rw [field,found];exact o.own_put ..
  · intro j lt ne;rw [field,field,found,node];exact kept lt ne

end JsProof.Objects.ArraySort.Dense
