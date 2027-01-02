import JSourceNestedFlow

/-!
A successful verdict characterizes all outcomes of both nested
expressions in every admissible caller. Rejection by either parser or
either metadata bound excludes a verdict.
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

def compare (left right : List String) : Option Pipeline.Verdict :=
  if fits left && fits right then Pipeline.compare left right else none

theorem within (a : parse texts = some ps) : fits texts = true :=
  (names_iff (parse_iff.mp a).1).mpr (parse_iff.mp a).2

theorem checked (l : parse left = some ps) (r : parse right = some qs) :
    compare left right = Pipeline.compare left right := by
  rw [compare,within l,within r]
  rfl

theorem none_iff (left right : List String) :
    compare left right = none ↔ ∃ src ∈ left ++ right,
      Param.accept src = none ∨ 9007199254740991 < (utf16 src).length := by
  have fitsBoth : (fits left && fits right) = fits (left ++ right) :=
    (List.all_append).symm
  rw [compare,fitsBoth]
  constructor
  · intro absent
    split at absent
    · obtain ⟨src,mem,bad⟩ := (Pipeline.none_iff _ _).mp absent
      exact ⟨src,mem,.inl bad⟩
    · next failed =>
      unfold fits at failed
      simp only [List.all_eq_true,decide_eq_true_eq] at failed
      apply Classical.byContradiction
      intro h
      exact failed (fun src mem => Nat.le_of_not_gt fun more => h ⟨src,mem,.inr more⟩)
  · rintro ⟨src,mem,bad|long⟩
    · have absent := (Pipeline.none_iff _ _).mpr ⟨src,mem,bad⟩
      rw [absent]
      split <;> rfl
    · split
      · next ok =>
        exact False.elim ((Nat.not_lt_of_ge (of_decide_eq_true ((List.all_eq_true.mp ok) _ mem))) long)
      · rfl

def Same (cfg : Input) (left right : List String) :=
  ∀ st cx n x, Entry st cx n x →
    ∃ (a b : St) (y : Flow.Val), Pipeline.Visible st.val a.val b.val ∧
      Returns cfg st cx left a y ∧ Returns cfg st cx right b y

theorem Same.accepted (h : Same cfg left right) :
    ∃ ps qs, parse left = some ps ∧ parse right = some qs := by
  obtain ⟨_,alloc⟩ := Pipe.basis.state.allocation
  have start := enter Pipe.basis alloc (x := .undef) (.primitive .undef)
  obtain ⟨_,_,_,_,⟨ps,l,_⟩,⟨qs,r,_⟩⟩ := h _ _ _ _ start
  exact ⟨ps,qs,l,r⟩

theorem form_iff (cfg : Input) (l : parse left = some ps) (r : parse right = some qs) :
    Same cfg left right ↔ Pipeline.form ps = Pipeline.form qs := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro diff
    obtain ⟨_,alloc⟩ := Pipe.basis.state.allocation
    have entry := enter Pipe.basis alloc (Pipeline.initial (Pipeline.probe_cases ps qs)).value
    obtain ⟨_,_,_,_,a,b⟩ := h _ _ _ _ entry
    exact Pipeline.separates diff ((outcome a.ran entry l).1.symm.trans (outcome b.ran entry r).1)
  · intro eq st cx n x entry
    obtain ⟨a,first⟩ := evaluate cfg entry (parse_iff.mp l).2
    obtain ⟨b,second⟩ := evaluate cfg entry (parse_iff.mp r).2
    refine ⟨a,b,_,Pipeline.visible first.prior second.prior,first.returns l,?_⟩
    rw [(Pipeline.form_iff _ _).mp eq x]
    exact second.returns r

theorem equivalent_iff (cfg : Input) (left right : List String) :
    compare left right = some .equivalent ↔ Same cfg left right := by
  constructor
  · rw [compare]
    split
    · next fit =>
      intro yes
      obtain ⟨ps,qs,l,r,_⟩ := Pipeline.comparison yes
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp fit
      exact (form_iff cfg (parse_iff.mpr ⟨l,(names_iff l).mp a⟩) (parse_iff.mpr ⟨r,(names_iff r).mp b⟩)).mpr
        ((Pipeline.flow_iff _ _).mp ((Pipeline.equivalent_flow l r).mp yes))
    · intro bad; cases bad
  · intro h
    obtain ⟨ps,qs,l,r⟩ := h.accepted
    rw [checked l r,Pipeline.equivalent_flow (parse_iff.mp l).1 (parse_iff.mp r).1,Pipeline.flow_iff]
    exact (form_iff cfg l r).mp h

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.within
#print axioms JsProof.JSCert.Source.Nested.checked
#print axioms JsProof.JSCert.Source.Nested.none_iff
#print axioms JsProof.JSCert.Source.Nested.Same.accepted
#print axioms JsProof.JSCert.Source.Nested.form_iff
#print axioms JsProof.JSCert.Source.Nested.equivalent_iff
