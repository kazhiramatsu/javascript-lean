import FlowTypedSwapRun

/-! The byte run carries a nonempty family of encodings, alongside
the universal checks on same-receiver indexed assignments. -/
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
variable {out : Objects.Value}

theorem pairs_valid (h : Pairs w le n i s t) (entry : ∀ u ∈ s, u.Valid) :
    ∀ u ∈ t, u.Valid := by
  induction h with
  | done => exact entry
  | next _ pair _ rest =>
    obtain ⟨_,_,_,_,_,_,_,_,a,_,b⟩ := pair
    exact rest ((one_iff.mp b).valid ((one_iff.mp a).valid entry))

def Reversed (w : Witness) (le : Bool) (n limit : Nat) (a : TypedSwaps.Row)
    (s t : Objects.DataViews.History) (out : Objects.Value) :=
  Cells w le limit a s ∧ w.length = some n ∧ n ≤ limit ∧
    Pairs w le n 0 s t ∧ Admits Objects.DataViews.Update.word t ∧
    ∀ pick, Admits pick t → Trace (reverse w le pick n 0 (n/2)) s out t

theorem reversed_iff : Reversed w le n limit a s t out ↔ Complete w le n limit a s t out := by
  constructor
  · rintro ⟨ready,size,range,pairs,ok,steps⟩
    have one := Flow.Linear.trace_iff.mp (steps _ ok)
    have two := Flow.Linear.trace_iff.mp (reverse_trace pairs ok).2
    exact ⟨ready,size,range,pairs_iff.mp pairs,(Prod.mk.inj (Option.some.inj (one.symm.trans two))).1⟩
  · rintro ⟨ready,size,range,steps,rfl⟩
    have pairs := pairs_iff.mpr steps
    exact ⟨ready,size,range,pairs,canonical (pairs_valid pairs ready.valid),
      fun _ h => (reverse_trace pairs h).2⟩

theorem count (h : Reversed w le n limit a s t out) :
    t.length = s.length + 2*(n/2) := by
  have bound := (reversed_iff.mp h).run.count
  rw [Nat.mul_zero,Nat.add_zero] at bound
  exact bound

end JsProof.Test262.TypedSwapComposition
