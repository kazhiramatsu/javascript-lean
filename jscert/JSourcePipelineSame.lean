import JSourcePipelineTrace
import JSourcePipelineFlow
import JSourcePipeExamples

/-!
Equality covers returned values, including the identity of any returned
object, and the complete initial object and environment records. It
requires unique final states separately on each side, across all callers.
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

structure Visible (s a b : T) : Prop where
  objects : ∀ k, IsObj (getObj s k) → getObj a k = getObj b k
  environments : ∀ k, Bound (s.atN 1) k → getKey (a.atN 1) k = getKey (b.atN 1) k

theorem visible {s a b : T} (left : Prior s a) (right : Prior s b) : Visible s a b :=
  ⟨fun k live => (left.1 k live).trans (right.1 k live).symm,
   fun k bound => (left.2 k bound).trans (right.2 k bound).symm⟩

def Same (cfg : Input) (left right : List String) :=
  ∀ (st : St) (recv : E .t_value) (x : Flow.Val), Pipe.Active st recv x →
    ∃ (a b : St) (y : Flow.Val), Visible st.val a.val b.val ∧
      ∀ caller t z, (Executes cfg caller recv st left x t z ↔ t = a ∧ z = y) ∧
        (Executes cfg caller recv st right x t z ↔ t = b ∧ z = y)

theorem initial (input : x = .undef ∨ x = Flow.flag true) :
    Pipe.Active F.state_initial_0 Pipe.receiver x := by
  refine ⟨Pipe.basis,Pipe.receiver_valid,?_⟩
  rcases input with rfl|rfl
  · exact .primitive .undef
  · exact .primitive (.boolean true)

theorem Same.accepted (h : Same cfg left right) :
    ∃ ps qs, Pipe.parse left = some ps ∧ Pipe.parse right = some qs := by
  obtain ⟨a,b,v,_,actual⟩ := h _ _ _ (initial (.inl rfl))
  obtain ⟨ps,l,_⟩ := (actual Binding.caller a v).1.mpr ⟨rfl,rfl⟩
  obtain ⟨qs,r,_⟩ := (actual Binding.caller b v).2.mpr ⟨rfl,rfl⟩
  exact ⟨ps,qs,l,r⟩

theorem Same.cross {caller' : Ctx} (h : Same cfg left right) (active : Pipe.Active st recv x)
    (l : Executes cfg caller recv st left x after y)
    (r : Executes cfg caller' recv st right x other z) :
    y = z ∧ Visible st.val after.val other.val := by
  obtain ⟨a,b,v,view,actual⟩ := h _ _ _ active
  obtain ⟨rfl,rfl⟩ := (actual _ _ _).1.mp l
  obtain ⟨rfl,rfl⟩ := (actual _ _ _).2.mp r
  exact ⟨rfl,view⟩

theorem same_iff (cfg : Input) (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    Same cfg left right ↔ form ps = form qs := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro diff
    have active := initial (probe_cases ps qs)
    obtain ⟨a,first⟩ := finish cfg l active
    obtain ⟨b,second⟩ := finish cfg r active
    exact separates diff (h.cross active (first.ran Binding.caller) (second.ran Binding.caller)).1
  · intro eq st recv x active
    obtain ⟨a,first⟩ := finish cfg l active
    obtain ⟨b,second⟩ := finish cfg r active
    rw [← (form_iff _ _).mp eq x] at second
    exact ⟨a,b,_,visible first.prior second.prior,fun c t z => ⟨first.exact c t z,second.exact c t z⟩⟩

theorem same_flow (cfg : Input) (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    Same cfg left right ↔ SameFlow ps qs :=
  (same_iff cfg l r).trans (flow_iff ps qs).symm

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.visible
#print axioms JsProof.JSCert.Source.Pipeline.initial
#print axioms JsProof.JSCert.Source.Pipeline.Same.accepted
#print axioms JsProof.JSCert.Source.Pipeline.Same.cross
#print axioms JsProof.JSCert.Source.Pipeline.same_iff
#print axioms JsProof.JSCert.Source.Pipeline.same_flow
