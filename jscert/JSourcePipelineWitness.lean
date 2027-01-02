import JSourcePipelineCheck

/-!
One of two primitive arguments always separates unequal accepted
pipelines. The same argument and results work in every admitted heap,
on the initial heap, and on both Flow machines.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def Produces (cfg : Input) (texts : List String) (x y : Flow.Val) :=
  ∃ ps, Pipe.parse texts = some ps ∧
    (∀ st recv, Pipe.Active st recv x → ∃ t, Finished cfg st texts recv x t y) ∧
    ∀ checked subject s q t,
      Flow.Runs (machine ps checked) (run ps subject x) s q t ↔ q = .ok y ∧ t = s

theorem produces (cfg : Input) (parsed : Pipe.parse texts = some ps) (x : Flow.Val) :
    Produces cfg texts x (Pipe.apply ps x) :=
  ⟨ps,parsed,fun _ _ active => finish cfg parsed active,fun checked subject s q t =>
    run_iff ps checked subject x s t q⟩

theorem Produces.reports (h : Produces cfg texts x y)
    (live : Invariant.Value F.state_initial_0.val (.val x)) : Pipe.Reports cfg texts x y := by
  obtain ⟨ps,parsed,start,flow⟩ := h
  obtain ⟨t,actual⟩ := start _ _ ⟨Pipe.basis,Pipe.receiver_valid,live⟩
  obtain ⟨qs,parsed',real⟩ := actual.ran Binding.caller
  have eq := Option.some.inj (parsed'.symm.trans parsed)
  subst qs
  exact ⟨ps,parsed,⟨t,real⟩,fun s => (flow true .undef s _ s).mpr ⟨rfl,rfl⟩⟩

def Difference (cfg : Input) (left right : List String) (x : Flow.Val) :=
  (x = .undef ∨ x = Flow.flag true) ∧
    ∃ a b, a ≠ b ∧ Produces cfg left x a ∧ Produces cfg right x b

theorem counterexample (cfg : Input) (h : compare left right = some (.different x)) :
    Difference cfg left right x := by
  obtain ⟨ps,qs,l,r,pair⟩ := comparison h
  unfold decidePair at pair
  split at pair
  · contradiction
  · next diff =>
    cases pair
    exact ⟨probe_cases ps qs,_,_,separates diff,produces cfg l _,produces cfg r _⟩

theorem Difference.actual (h : Difference cfg left right x) :
    ∃ a b, a ≠ b ∧ Pipe.Reports cfg left x a ∧ Pipe.Reports cfg right x b := by
  obtain ⟨input,a,b,diff,l,r⟩ := h
  have live := (initial input).value
  exact ⟨a,b,diff,l.reports live,r.reports live⟩

theorem Difference.refutes (h : Difference cfg left right x) : ¬ Same cfg left right := by
  obtain ⟨input,a,b,diff,⟨_,_,l,_⟩,⟨_,_,r,_⟩⟩ := h
  have active := initial input
  obtain ⟨_,first⟩ := l _ _ active
  obtain ⟨_,second⟩ := r _ _ active
  exact fun same => diff (same.cross active (first.ran Binding.caller) (second.ran Binding.caller)).1

theorem different_iff (cfg : Input) (left right : List String) :
    (∃ x, compare left right = some (.different x)) ↔ ∃ x, Difference cfg left right x := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,counterexample cfg h⟩
  · rintro ⟨x,h⟩
    have ⟨_,_,_,_,⟨ps,l,_⟩,⟨qs,r,_⟩⟩ := h
    have diff := fun eq => h.refutes ((same_iff cfg l r).mpr eq)
    exact ⟨_,(parsed l r).trans (congrArg some (ite_eq_right diff))⟩

theorem exhaustive (cfg : Input) (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    Same cfg left right ∨ ∃ x, compare left right = some (.different x) ∧ Difference cfg left right x := by
  cases result : decidePair ps qs with
  | equivalent => exact .inl ((equivalent_iff cfg left right).mp ((parsed l r).trans (congrArg some result)))
  | different arg =>
    have actual := (parsed l r).trans (congrArg some result)
    exact .inr ⟨arg,actual,counterexample cfg actual⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.produces
#print axioms JsProof.JSCert.Source.Pipeline.Produces.reports
#print axioms JsProof.JSCert.Source.Pipeline.counterexample
#print axioms JsProof.JSCert.Source.Pipeline.Difference.actual
#print axioms JsProof.JSCert.Source.Pipeline.Difference.refutes
#print axioms JsProof.JSCert.Source.Pipeline.different_iff
#print axioms JsProof.JSCert.Source.Pipeline.exhaustive
