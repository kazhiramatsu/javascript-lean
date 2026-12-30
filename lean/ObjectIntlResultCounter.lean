import ObjectIntlResultNames
import ObjectArrayDenseTrace

/-!
The expected literal is created before enumeration. Indexing it at
i-1 and i reads own strings both for the probes and for interpolation
in the diagnostic. The positive counted loop ends exactly at its length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Number)
open Enumerate (spelling ContainsAt)
open ArrayCallback.Dense (Suffix start)
variable {S : Type}

inductive Counter (source actual : Object) (bound : Nat) : Nat → Prop where
  | stop : (Number.ofNat bound).lt (.ofNat bound) = false → Counter source actual bound bound
  | more :
      i + 1 < bound → (Number.ofNat (i+1)).lt (.ofNat bound) = true →
      source.own (Assign.indexKey i) = some (.fresh (spelling left)) →
      source.own (Assign.indexKey (i+1)) = some (.fresh (spelling right)) →
      ContainsAt actual left j → ContainsAt actual right k →
      (Number.ofNat j).lt (.ofNat k) = true →
      Counter source actual bound (i+2) → Counter source actual bound (i+1)

variable {expected actual : Object} {xs : List Value} {id : ObjectId}
  {factory : Arrays.Factory S} {u v : Heap S}

theorem inLiteral (made : Enumerate.Created factory u xs id v)
    (node : v.node id = some expected) (i : Nat) (lt : i < xs.length) :
    expected.own (Assign.indexKey i) = (Arrays.slot (xs.map some) i).map Descriptor.fresh := by
  obtain ⟨o,n,ok⟩ := made.index i (Nat.lt_of_lt_of_le lt made.bounded)
  rw [node] at n
  cases n
  rw [Enumerate.dense_at]
  exact ok

theorem Loop.counted {tail k n} (step : Loop actual k tail)
    (made : Enumerate.Created factory u xs id v) (node : v.node id = some expected)
    (pos : Suffix xs n ((k::tail).map spelling)) :
    Counter expected actual xs.length (n+1) := by
  induction step generalizing n with
  | done =>
    have zero : n + 1 = xs.length := pos.1
    rw [zero]; exact .stop (Number.lt_irrefl _)
  | next prev curr good _ ih =>
    obtain ⟨lim,first,more⟩ := pos.next
    obtain ⟨limit,second,_⟩ := more.next
    refine .more limit ?_ ?_ ?_ prev curr good (ih more)
    · rw [Number.natural_lt_bound _ (Nat.le_trans made.bounded (by decide))]
      exact decide_eq_true limit
    · rw [inLiteral made node _ lim,first]; rfl
    · rw [inLiteral made node _ limit,second]; rfl

theorem Execution.counted {f host fill o enabled slots self h call box expected i t e out j a}
    (ok : Execution f host fill o enabled slots self h factory call box expected i t e u out j a) :
    ∃ source, out.heap.node e = some source ∧
      Arrays.lengthOf source = some (expected.length+1,true) ∧
      Counter source a (expected.length+1) 1 := by
  obtain ⟨source,node,_,length,_⟩ := (Execution.literal ok).length
  have counter := (Execution.loop ok).counted (Execution.literal ok) node (start _)
  rw [List.length_map,List.length_cons] at length counter
  exact ⟨source,(Execution.created ok).preserves node,length,counter⟩

end JsProof.Objects.Intl.ResultTable
