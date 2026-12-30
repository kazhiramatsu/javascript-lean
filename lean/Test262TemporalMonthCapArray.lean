import Test262TemporalMonthCapBody

/-!
A dense array exposes both its remaining values and the exact
length at each iterator step. The same invariant covers the outer
array and the shorter arrays in tuple destructuring.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {h h' : Heap S} {vs : List Objects.Value} {v : Objects.Value}

structure Dense (h : Heap S) (j n : Nat) (vs : List Objects.Value) : Prop where
  width : ∃ o, h.node j = some o ∧ Arrays.lengthOf o = some (n+vs.length,true)
  values : ∀ k, k < vs.length → ∃ o, h.node j = some o ∧
    o.own (Assign.indexKey (n+k)) = (Enumerate.element vs k).map Descriptor.fresh

theorem Dense.keep (d : Dense h j n vs) (kept : Preserves h h') : Dense h' j n vs := by
  obtain ⟨o,node,len⟩ := d.width
  refine ⟨⟨o,kept _ _ node,len⟩,fun k hk => ?_⟩
  obtain ⟨x,loc,slot⟩ := d.values k hk
  exact ⟨x,kept _ _ loc,slot⟩

theorem Dense.next (d : Dense h j n (v::vs)) : TagOrder.Read h j n v ∧ Dense h j (n+1) vs := by
  obtain ⟨_,node,slot⟩ := d.values 0 (Nat.zero_lt_succ _)
  refine ⟨fun _ => ⟨_,.own node slot,.data⟩,?_,fun k hk => ?_⟩
  · rw [Nat.add_assoc,Nat.add_comm 1 vs.length]
    exact d.width
  · rw [Nat.add_assoc,Nat.add_comm 1 k]
    exact d.values (k+1) (Nat.succ_lt_succ hk)

structure Allocated (r : Realm) (w : World S) (vs : List Objects.Value)
    (j : ObjectId) (t : World S) : Prop where
  made : Enumerate.Created (factory (host r) S) w.heap vs j t.heap
  dense : Dense t.heap j 0 vs
  kept : w.extendsHeap t

theorem allocate (r : Realm) (w : World S) (small : vs.length ≤ Arrays.maxLength) :
    ∃ t j, Allocated r w vs j t := by
  obtain ⟨j,h,hit⟩ := Enumerate.create_small (factory (host r) S) w.heap small
  have made := Enumerate.created hit
  refine ⟨exposed w h,j,made,⟨?_,?_⟩,made.brand,?_⟩
  · obtain ⟨a,node,_,len,_⟩ := made.length
    rw [Nat.zero_add]
    exact ⟨a,node,len⟩
  · intro k hk
    rw [Nat.zero_add]
    exact made.index k (Nat.lt_of_lt_of_le hk small)
  · intro i o node
    exact ⟨made.preserves node,ite_eq_left (Heap.node_lt node)⟩

end JsProof.Test262.TemporalMonthCap
