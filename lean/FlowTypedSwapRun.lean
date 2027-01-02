import FlowTypedSwapPair

/-! The two reads precede both writes. One encoding is used throughout
each complete execution. An encoding valid for the final history also
applies to every prefix, by extension of both write histories. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwapComposition
open TypedSwaps
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Mirror (upper)
open Objects.DataViews (Admits Encoding replay canonical)
open Values (Datum)
open Flow.Linear (Code ask ask_iff)
open DataViewFlow (Trace)
open TypedStorage (probe probe_iff)
open TypedWithComposition (one_iff)
open TypedColumnPlans (lane)
variable {w : Witness} {le : Bool} {i j n limit : Nat}
  {x y : Datum} {s t : Objects.DataViews.History} {a : TypedSwaps.Row}
variable {pick : Encoding}

def swap (w : Witness) (le : Bool) (pick : Encoding) (i j : Nat) :
    Code Objects.DataViews.History Unit :=
  .read fun h =>
    ask (probe ⟨w,le,replay pick h⟩ i) fun x =>
    ask (probe ⟨w,le,replay pick h⟩ j) fun y =>
      (lane w le i y).bind fun _ =>
      (lane w le j x).bind fun _ => .done ()

theorem swap_trace (h : Paired w le i j s t) (ok : Admits pick t) :
    Admits pick s ∧ Trace (swap w le pick i j) s () t := by
  obtain ⟨_,_,x,y,r,a,b,_,left,_,right⟩ := h
  have entry : Admits pick s := fun u hit =>
    ok u ((one_iff.mp right).extends ((one_iff.mp left).extends hit))
  refine ⟨entry,Flow.VM.execution_iff.mpr (.read (ask_iff.mpr ⟨x,a pick entry,?_⟩))⟩
  exact ask_iff.mpr ⟨y,b pick entry,Flow.Runs.bind_iff.mpr
    ⟨y,r,Flow.VM.execution_iff.mp left,Flow.Runs.bind_iff.mpr
      ⟨x,t,Flow.VM.execution_iff.mp right,.done⟩⟩⟩

def reverse (w : Witness) (le : Bool) (pick : Encoding) (n : Nat) :
    Nat → Nat → Code Objects.DataViews.History Objects.Value
  | _,0 => .done (.object w.id)
  | i,k+1 =>
    (swap w le pick i (upper n i)).bind fun _ => reverse w le pick n (i+1) k

inductive Pairs (w : Witness) (le : Bool) (n : Nat) :
    Nat → Objects.DataViews.History → Objects.DataViews.History → Prop where
  | done {s : Objects.DataViews.History} : Pairs w le n (n/2) s s
  | next {i : Nat} {s t r : Objects.DataViews.History} : i < n/2 → Paired w le i (upper n i) s r →
      Pairs w le n (i+1) r t → Pairs w le n i s t

theorem pairs_iff : Pairs w le n i s t ↔ Steps w le n i s t := by
  constructor
  · intro ok
    induction ok with
    | done => exact .done
    | next hi p _ ih => exact .more hi (paired_iff.mp p) ih
  · intro ok
    induction ok with
    | done => exact .done
    | more hi p _ ih => exact .next hi (paired_iff.mpr p) ih

theorem reverse_trace (h : Pairs w le n i s t) (ok : Admits pick t) :
    Admits pick s ∧ Trace (reverse w le pick n i (n/2-i)) s (.object w.id) t := by
  induction h with
  | done =>
    rw [Nat.sub_self,reverse]
    exact ⟨ok,.refl⟩
  | @next i s t r hi step _ ih =>
    obtain ⟨previous,rest⟩ := ih ok
    obtain ⟨initial,first⟩ := swap_trace step previous
    have count : n/2-i = n/2-(i+1)+1 := by
      rw [Nat.sub_succ]
      exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hi)).symm
    rw [count,reverse]
    exact ⟨initial,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(),_,Flow.VM.execution_iff.mp first,Flow.VM.execution_iff.mp rest⟩)⟩

end JsProof.Test262.TypedSwapComposition
