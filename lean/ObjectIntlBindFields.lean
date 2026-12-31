import ObjectIntlBindPair

/-!
Destructure all elements of a dense array without a rest binding. Even
after its final value, the iterator remains live. Perform IteratorClose
after exactly the requested pulls and preserve all previously allocated
objects. This proof works for every representable array length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BindFields
open BindPair (Pull active after cursor Chain)
open Iteration Assignment
open Iteration.Indexed
open ArrayJoin (item)
open ArrayJoin.Dense (array)

variable {S : Type}

inductive Pulled (i : ObjectId) : Heap S → Nat → List Value → Heap S → Prop where
  | done : Pulled i h k [] h
  | next : Pull h i k v u → Pulled i u (k+1) vs t → Pulled i h k (v::vs) t

variable {h : Heap S} {i k : Nat} {xs ys : List Value}

theorem pull {v} (node : h.node i = some (array id xs)) (small : xs.length ≤ Arrays.maxLength)
    (live : k < xs.length) (hit : (array id xs).own (Assign.indexKey k) = some (.fresh v)) :
    Pull h i k v (after h v) := by
  have bound := Nat.le_trans small (by decide : Arrays.maxLength ≤ ArraySearch.limit)
  have size := Literal.length node (n:=xs.length) rfl bound
  have result : (after h v).node h.nodes.length = some (IteratorResult.object 0 v false) :=
    h.node_allocate _
  refine ⟨?_,Literal.read_data result (w:=true) (e:=true) (c:=true) rfl,
    Literal.read_data result (w:=true) (e:=true) (c:=true) rfl,
    fun _ _ old => Heap.allocate_preserves old _⟩
  have len : (plain ⟨0,1⟩).length (active h i k) i = some (xs.length,active h i k) := by
    dsimp only [Indexed.plain,active]
    rw [size];rfl
  have read : (plain ⟨0,1⟩).element (active h i (k+1)) i k = some (v,active h i (k+1)) := by
    dsimp only [Indexed.plain,active]
    rw [Literal.read_data node hit];rfl
  exact .emit rfl len bound live (.value read)

theorem pulls (node : h.node i = some (array id xs)) (small : xs.length ≤ Arrays.maxLength)
    (left : xs.length = k + ys.length)
    (slots : ∀ j v, item ys j = some v →
      (array id xs).own (Assign.indexKey (k+j)) = some (.fresh v)) :
    ∃ t, Pulled i h k ys t ∧ ∀ a o, h.node a = some o → t.node a = some o := by
  induction ys generalizing h k with
  | nil => exact ⟨h,.done,fun _ _ seen => seen⟩
  | cons v vs ih =>
    have next : xs.length = k+1+vs.length := by
      rw [Nat.add_assoc,Nat.add_comm 1];exact left
    have rest : ∀ a x, item vs a = some x →
        (array id xs).own (Assign.indexKey (k+1+a)) = some (.fresh x) := by
      intro a x hit
      rw [Nat.add_assoc,Nat.add_comm 1];exact slots (a+1) x hit
    have step := pull node small (show k < xs.length by rw [next];exact Nat.le_add_right _ _)
      (slots 0 v rfl)
    obtain ⟨t,steps,kept⟩ := ih (step.retained _ _ node) next rest
    exact ⟨t,.next step steps,fun a o old => kept _ _ (step.retained a o old)⟩

def Destructured (h : Heap S) (i : ObjectId) (xs : List Value) :=
  ∃ t, Pulled i (h.allocate cursor).2 0 xs t ∧
    (∀ hooks, Closing.Closed hooks t h.nodes.length (.normal ()) (.normal (),t)) ∧
    ∀ j o, h.node j = some o → t.node j = some o

theorem bind (chain : Chain h) (node : h.node i = some (array id xs))
    (small : xs.length ≤ Arrays.maxLength) : Destructured h i xs := by
  have suffix : xs.length = 0 + xs.length := (Nat.zero_add _).symm
  obtain ⟨t,scan,kept⟩ := pulls (Heap.allocate_preserves node cursor) small suffix
    (fun j v yes => by rw [Nat.zero_add]; exact ArrayJoin.Dense.property id small yes)
  have first (a o) (hit : h.node a = some o) := kept a o (Heap.allocate_preserves hit cursor)
  have proto : Chain t :=
    ⟨first _ _ chain.root,first _ _ chain.parentNode,first _ _ chain.protoNode⟩
  have live := kept _ _ (Heap.node_allocate h cursor)
  have enough : 3 ≤ h.nodes.length := Heap.node_lt chain.protoNode
  exact ⟨t,scan,BindPair.closed proto live (Nat.lt_of_le_of_lt enough (Heap.node_lt live)),first⟩

end JsProof.Objects.Intl.BindFields
