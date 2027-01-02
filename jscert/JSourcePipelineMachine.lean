import JSourcePipelineContext

/-!
Executable comparison uses a common fuel threshold for the two sides.
A pair of exhausted attempts cannot establish equality. Any completed
attempt already gives the unique result, regardless of its fuel.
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

def evaluate (ps : List Package) (subject x : Flow.Val) (s : Flow.World) (fuel : Nat) :=
  Flow.run (Flow.expand (Pipe.functions 0 ps)) fuel (run ps subject x) s

theorem completed {subject : Flow.Val} {s t : Flow.World} {q : Flow.Reply}
    (success : evaluate ps subject x s n = .done q t) :
    q = .ok (Pipe.apply ps x) ∧ t = s :=
  (run_iff ps false subject x s t q).mp
    (Flow.run_sound (m := Flow.system (Pipe.functions 0 ps)) success)

theorem joint (ps qs : List Package) (subject x : Flow.Val) (s : Flow.World) :
    ∃ k, ∀ fuel ≥ k,
      evaluate ps subject x s fuel = .done (.ok (Pipe.apply ps x)) s ∧
      evaluate qs subject x s fuel = .done (.ok (Pipe.apply qs x)) s := by
  obtain ⟨a,l⟩ := Pipe.Linked.terminates (Pipe.linked ps) subject x s
  obtain ⟨b,r⟩ := Pipe.Linked.terminates (Pipe.linked qs) subject x s
  exact ⟨max a b,fun fuel h => ⟨l fuel (Nat.max_le.mp h).1,r fuel (Nat.max_le.mp h).2⟩⟩

def EventuallyEqual (ps qs : List Package) :=
  ∀ subject x s, ∃ k, ∀ fuel ≥ k, ∃ y,
    evaluate ps subject x s fuel = .done (.ok y) s ∧
    evaluate qs subject x s fuel = .done (.ok y) s

theorem eventually_iff (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    compare left right = some .equivalent ↔ EventuallyEqual ps qs := by
  rw [equivalent_flow l r,flow_iff,form_iff]
  constructor
  · intro h subject x s
    obtain ⟨k,ok⟩ := joint ps qs subject x s
    exact ⟨k,fun fuel bound => ⟨_,(ok fuel bound).1,by rw [h]; exact (ok fuel bound).2⟩⟩
  · intro h x
    obtain ⟨k,ok⟩ := h .undef x (Flow.Module.initial (Pipe.functions 0 ps))
    obtain ⟨y,first,second⟩ := ok k (Nat.le_refl k)
    exact Except.ok.inj ((completed first).1.symm.trans (completed second).1)

theorem executed (cfg : Input) (h : compare left right = some (.different x))
    (subject : Flow.Val) (s : Flow.World) :
    ∃ ps qs a b k, Pipe.parse left = some ps ∧ Pipe.parse right = some qs ∧ a ≠ b ∧
      Pipe.Reports cfg left x a ∧ Pipe.Reports cfg right x b ∧
      ∀ fuel ≥ k, evaluate ps subject x s fuel = .done (.ok a) s ∧
        evaluate qs subject x s fuel = .done (.ok b) s := by
  obtain ⟨ps,qs,l,r,pair⟩ := comparison h
  unfold decidePair at pair
  split at pair
  · contradiction
  · next diff =>
    cases pair
    obtain ⟨k,ok⟩ := joint ps qs subject (probe ps qs) s
    have live := (initial (probe_cases ps qs)).value
    exact ⟨ps,qs,_,_,k,l,r,separates diff,(produces cfg l _).reports live,
      (produces cfg r _).reports live,ok⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.completed
#print axioms JsProof.JSCert.Source.Pipeline.joint
#print axioms JsProof.JSCert.Source.Pipeline.eventually_iff
#print axioms JsProof.JSCert.Source.Pipeline.executed
