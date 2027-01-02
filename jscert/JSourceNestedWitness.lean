import JSourceNestedCompare

/-!
A differing verdict supplies a concrete argument on the initial heap.
Both programs also have the same separate results on every other entry
with that input. Their final stores can differ in private locations.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

theorem different (h : compare left right = some (.different x)) :
    ∃ ps qs, parse left = some ps ∧ parse right = some qs ∧
      x = Pipeline.probe ps qs ∧ Pipe.apply ps x ≠ Pipe.apply qs x := by
  unfold compare at h
  split at h
  · next fit =>
    obtain ⟨ps,qs,l,r,pair⟩ := Pipeline.comparison h
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp fit
    unfold Pipeline.decidePair at pair
    split at pair
    · contradiction
    · next diff =>
      cases pair
      exact ⟨ps,qs,parse_iff.mpr ⟨l,(names_iff l).mp a⟩,parse_iff.mpr ⟨r,(names_iff r).mp b⟩,
        rfl,Pipeline.separates diff⟩
  · contradiction

theorem counterexample (cfg : Input) (h : compare left right = some (.different x)) :
    (x = .undef ∨ x = Flow.flag true) ∧ ¬ Same cfg left right ∧
    ∃ y z, y ≠ z ∧
      (∀ st cx n, Entry st cx n x → ∃ a b, Pipeline.Visible st.val a.val b.val ∧
        Returns cfg st cx left a y ∧ Returns cfg st cx right b z) ∧
      ∃ cx n a b, Entry F.state_initial_0 cx n x ∧
        Returns cfg F.state_initial_0 cx left a y ∧ Returns cfg F.state_initial_0 cx right b z ∧
        Pipe.Reports cfg left x y ∧ Pipe.Reports cfg right x z := by
  obtain ⟨ps,qs,l,r,rfl,diff⟩ := different h
  have valid := Pipeline.probe_cases ps qs
  have base := (Pipeline.initial valid).value
  have casesAll : ∀ st cx n, Entry st cx n (Pipeline.probe ps qs) →
      ∃ (a b : St), Pipeline.Visible st.val a.val b.val ∧
        Returns cfg st cx left a (Pipe.apply ps (Pipeline.probe ps qs)) ∧
        Returns cfg st cx right b (Pipe.apply qs (Pipeline.probe ps qs)) := by
    intro st cx n entry
    obtain ⟨a,first⟩ := evaluate cfg entry (parse_iff.mp l).2
    obtain ⟨b,second⟩ := evaluate cfg entry (parse_iff.mp r).2
    exact ⟨a,b,Pipeline.visible first.prior second.prior,first.returns l,second.returns r⟩
  obtain ⟨n,alloc⟩ := Pipe.basis.state.allocation
  have start := enter Pipe.basis alloc base
  obtain ⟨a,b,_,first,second⟩ := casesAll _ _ n start
  refine ⟨valid,?_,_,_,diff,casesAll,_,n,a,b,start,first,second,
    (Pipeline.produces cfg (parse_iff.mp l).1 _).reports base,
    (Pipeline.produces cfg (parse_iff.mp r).1 _).reports base⟩
  intro same
  have equal := (form_iff cfg l r).mp same
  exact diff ((Pipeline.form_iff _ _).mp equal _)

theorem matches_pipeline (cfg : Input) (l : parse left = some ps) (r : parse right = some qs) :
    Same cfg left right ↔ Pipeline.Same cfg left right :=
  (form_iff cfg l r).trans
    (Pipeline.same_iff cfg (parse_iff.mp l).1 (parse_iff.mp r).1).symm

theorem same_clients (cfg : Input) (l : parse left = some ps) (r : parse right = some qs) :
    Same cfg left right ↔ Pipeline.SameClients cfg left right := by
  rw [← equivalent_iff,checked l r,Pipeline.adaptive_iff cfg]

theorem same_flow (cfg : Input) (l : parse left = some ps) (r : parse right = some qs) :
    Same cfg left right ↔ Pipeline.SameFlow ps qs :=
  (form_iff cfg l r).trans (Pipeline.flow_iff ps qs).symm

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.different
#print axioms JsProof.JSCert.Source.Nested.counterexample
#print axioms JsProof.JSCert.Source.Nested.matches_pipeline
#print axioms JsProof.JSCert.Source.Nested.same_clients
#print axioms JsProof.JSCert.Source.Nested.same_flow
