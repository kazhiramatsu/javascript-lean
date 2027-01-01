import FlowTypedSearchScan

/-!
Recover the exact snapshot obligations from an invocation. Invalid
or empty typed arrays have no obligations. A successful conversion
uses the captured positive length and the resulting storage state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}


open ArraySearch (window)
open TypedArrays.Search (matched result)

def Snapshots (d : Backing S A) (p : Input S) (s : S) : Prop :=
  ∀ n off u, p.length s = some (n+1) → p.convert s = (.normal off,u) →
    Probes (d.query p u (window p.method (n+1) off)) (d.heap u) (p.read u)

theorem snapshots_iff : Snapshots d p s ↔ Faithful d p s :=
  ⟨fun seen n off u len conv => probes_iff.mp (seen n off u len conv),
    fun ok n off u len conv => probes_iff.mpr (ok n off u len conv)⟩

theorem snapshots {out : Objects.Completion Objects.Value × S} (run : Invoked d p s out) :
    Snapshots d p s := by
  intro n off v size seen
  cases run with
  | invalid len | empty len => cases len.symm.trans size
  | invalidIndex _ bad | thrown _ bad => cases bad.symm.trans seen
  | searched len done stable =>
    cases len.symm.trans size
    cases done.symm.trans seen
    exact probes_iff.mpr stable.stable

theorem scanned (ok : Probes q h r) :
    ∃ tr, effect (scan q) h = some (tr,h) ∧
      tr.result = .normal (result q.method q.needle r q.window) := by
  obtain ⟨_,tr,ran,answer⟩ := searched_iff.mpr (matched (probes_iff.mp ok))
  exact ⟨tr,trace_iff.mp ran,answer⟩

theorem first {k : Nat} (ran : Searched q h r (some k)) :
    ∃ j v, ArraySearch.Prefix q h 0 h j ∧ j < q.window.count ∧ k = q.window.index j ∧
      k < q.window.length ∧ observe q.method r k = some v ∧
      ArraySearch.equal q.method v q.needle = true :=
  (searched_iff.mp ran).first

theorem missed (ran : Searched q h r none) :
    ArraySearch.Prefix q h 0 h q.window.count :=
  (searched_iff.mp ran).none

end JsProof.Test262.TypedSearchComposition
