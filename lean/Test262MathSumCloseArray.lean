import Test262MathSumCloseRealm

/-!
One actual values-iterator step over a dense data array. The rest is a passive window of array slots, with no claim that another next call occurs after the invalid value. The default iterator has no return method anywhere in its projected prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

open Iteration.Indexed
open ArrayJoin (item)
open Assign (indexKey lengthKey)

def layout : Layout := ⟨0,0⟩
def w (h : Memory) (a k : Nat) : World Counts := ⟨h,⟨some a,.value,k⟩⟩

structure Preserves (h t : Memory) : Prop where
  slots : ∀ i o, h.node i = some o → t.node i = some o
  counters : t.extra = h.extra

variable {h t u : Memory} {o : Object} {a k n : Nat} {xs : List Objects.Value}

theorem Preserves.compose (l : Preserves h t) (r : Preserves t u) : Preserves h u :=
  ⟨fun i obj found => r.slots i obj (l.slots i obj found),r.counters.trans l.counters⟩

theorem allocate_stable (h : Memory) (o : Object) : Preserves h (h.allocate o).2 :=
  ⟨fun _ _ hit => Heap.allocate_preserves hit _,rfl⟩

theorem absent (kept : Preserves (realm c) h) (prior : Objects.Completion Number) :
    Closed hooks h 3 prior (prior,h) := by
  have iter : h.node 3 = some {prototype := some 2} := kept.slots _ _ rfl
  have path : Search h 3 returnKey 4 none :=
    .parent iter rfl rfl
      (.parent (kept.slots 2 {prototype := some 1} rfl) rfl rfl
      (.parent (kept.slots 1 {prototype := some 0} rfl) rfl rfl
      (.missing (kept.slots 0 {} rfl) rfl rfl)))
  have room : 4 ≤ h.nodes.length := Heap.node_lt iter
  exact ⟨_,⟨none,path.mono room,.absent⟩,Assignment.Closing.absent _ _⟩

structure Window (h : Memory) (a k : Nat) (xs : List Objects.Value) : Prop where
  array : ∃ o n, h.node a = some o ∧ o.own lengthKey = some (Arrays.lengthDesc n true) ∧
    n ≤ ArraySearch.limit ∧ n = k+xs.length ∧
    ∀ i v, item xs i = some v → o.own (indexKey (k+i)) = some (.fresh v)

theorem dense (node : h.node a = some (ArrayJoin.Dense.array id xs))
    (small : xs.length ≤ Arrays.maxLength) : Window h a 0 xs := by
  refine ⟨_,xs.length,node,rfl,Nat.le_trans small (by decide),(Nat.zero_add _).symm,?_⟩
  intro i v hit
  rw [Nat.zero_add]
  exact ArrayJoin.Dense.property id small hit

structure One (h : Memory) (a k : Nat) (x : Objects.Value) (t : Memory) : Prop where
  step : ∃ j, Step (plain layout) (w h a k) (j,w t a (k+1)) ∧
    read t j doneKey = some (.primitive (.flag false)) ∧ read t j valueKey = some x
  keeps : Preserves h t

theorem head (arr : Window h a k (x::xs)) : ∃ t, One h a k x t ∧ Window t a (k+1) xs := by
  obtain ⟨o,n,node,field,small,left,slots⟩ := arr.array
  let init := w h a k
  let next := emit layout (advance init k) x false
  have result := (emitted layout (advance init k) x false).2
  have keep : next.2.heap.node a = some o := result.2.2.1 a _ node
  have remain : n = k+1+xs.length := by
    rw [Nat.add_assoc,Nat.add_comm 1];exact left
  have rest : ∀ i v, item xs i = some v → o.own (indexKey (k+1+i)) = some (.fresh v) := by
    intro i v hit
    rw [Nat.add_assoc,Nat.add_comm 1];exact slots (i+1) v hit
  have len : (plain layout).length init a = some (n,init) :=
    congrArg (fun s => s.map (fun j => (j,init))) (Literal.length node field small)
  have value : (plain layout).element (advance init k) a k = some (x,advance init k) :=
    congrArg (fun s => s.map (fun v => (v,advance init k))) (Literal.read_data node (slots 0 x rfl))
  have live : k < n := by rw [remain];exact Nat.le_add_right _ _
  exact ⟨next.2.heap,⟨⟨next.1,.emit (a:=a) rfl len small live (.value value),
      Literal.read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl,
      Literal.read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl⟩,
    result.2.2.1,result.2.2.2⟩,⟨o,n,keep,field,small,remain,rest⟩⟩

end JsProof.Test262.MathSumClose
