import JSourcePipelineWitness
import JSourcePipelineBoundary

/-!
Substitution is for a pipeline of accepted unary stages. Prefix and
suffix may themselves be replaced by equivalent source lists.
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

variable {p q : List Package} {before tail first second : List String}

theorem accepted_append (a : Pipe.parse left = some ps) (b : Pipe.parse right = some qs) :
    Pipe.parse (left ++ right) = some (ps ++ qs) := by
  apply (Pipe.parse_iff _ _).mpr
  rw [(Pipe.parse_iff _ _).mp a,(Pipe.parse_iff _ _).mp b,List.map_append]

theorem Same.refl (cfg : Input) (a : Pipe.parse left = some ps) : Same cfg left left :=
  (same_iff cfg a a).mpr rfl

theorem Same.symm (h : Same cfg left right) : Same cfg right left := by
  obtain ⟨ps,qs,a,b⟩ := h.accepted
  exact (same_iff _ b a).mpr ((same_iff _ a b).mp h).symm

theorem Same.trans (a : Same cfg left texts) (b : Same cfg texts right) : Same cfg left right := by
  obtain ⟨ps,mid,l,m⟩ := a.accepted
  obtain ⟨_,qs,_,r⟩ := b.accepted
  exact (same_iff _ l r).mpr (((same_iff _ l m).mp a).trans ((same_iff _ m r).mp b))

theorem Same.append (a : Same cfg left right) (b : Same cfg first second) :
    Same cfg (left ++ first) (right ++ second) := by
  obtain ⟨ps,qs,l,r⟩ := a.accepted
  obtain ⟨p,q,f,s⟩ := b.accepted
  apply (same_iff cfg (accepted_append l f) (accepted_append r s)).mpr
  apply (form_iff _ _).mpr
  intro x
  rw [Pipe.apply_append,Pipe.apply_append,
    (form_iff _ _).mp ((same_iff _ l r).mp a),
    (form_iff _ _).mp ((same_iff _ f s).mp b)]

theorem Same.replace (h : Same cfg left right) (a : Pipe.parse before = some p)
    (b : Pipe.parse tail = some q) :
    Same cfg (before ++ left ++ tail) (before ++ right ++ tail) :=
  ((Same.refl cfg a).append h).append (Same.refl cfg b)

theorem contextual_iff (cfg : Input) (left right : List String) :
    compare left right = some .equivalent ↔
      ∀ before tail p q, Pipe.parse before = some p → Pipe.parse tail = some q →
        Same cfg (before ++ left ++ tail) (before ++ right ++ tail) := by
  rw [equivalent_iff cfg]
  constructor
  · exact fun h _ _ _ _ a b => h.replace a b
  · intro h
    simpa only [List.nil_append,List.append_nil] using h [] [] [] [] rfl rfl

theorem two_tests (cfg : Input) (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    Same cfg left right ↔
      ∀ x, (x = .undef ∨ x = Flow.flag true) → ∀ y,
        (Pipe.Reports cfg left x y ↔ Pipe.Reports cfg right x y) := by
  constructor
  · intro h x input y
    have eq := (form_iff _ _).mp ((same_iff cfg l r).mp h) x
    have live := (initial input).value
    rw [(Pipe.parse_iff _ _).mp l,(Pipe.parse_iff _ _).mp r,
      Pipe.reports_iff cfg ps live,Pipe.reports_iff cfg qs live,eq]
  · intro tests
    rcases exhaustive cfg l r with same|⟨x,_,h⟩
    · exact same
    · obtain ⟨a,b,diff,first,second⟩ := h.actual
      have also := (tests x h.1 a).mp first
      have live := (initial h.1).value
      rw [(Pipe.parse_iff _ _).mp r,Pipe.reports_iff cfg qs live] at also second
      exact False.elim (diff (also.trans second.symm))

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.accepted_append
#print axioms JsProof.JSCert.Source.Pipeline.Same.refl
#print axioms JsProof.JSCert.Source.Pipeline.Same.symm
#print axioms JsProof.JSCert.Source.Pipeline.Same.trans
#print axioms JsProof.JSCert.Source.Pipeline.Same.append
#print axioms JsProof.JSCert.Source.Pipeline.Same.replace
#print axioms JsProof.JSCert.Source.Pipeline.contextual_iff
#print axioms JsProof.JSCert.Source.Pipeline.two_tests
