import JSourceNestedCompile

/-!
Expression-only observations are equivalent to the source comparison.
Replacing a subchain is sound when the same accepted prefix and suffix
are wrapped around either side.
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

variable {f : E .t_expr} {before tail : List String} {a b : List Package}

def ReturnsAt (cfg : Input) (st : St) (cx : Ctx) (e : E .t_expr) (post : St) (y : Flow.Val) :=
  (∃ out, Execution.Derives cfg (.expr st cx e out)) ∧
    ∀ out, Execution.Derives cfg (.expr st cx e out) ↔ out.val = DefaultCall.answer post y

def Equivalent (cfg : Input) (e f : E .t_expr) :=
  ∀ st cx n x, Entry st cx n x →
    ∃ (a b : St) (y : Flow.Val), Pipeline.Visible st.val a.val b.val ∧
      ReturnsAt cfg st cx e a y ∧ ReturnsAt cfg st cx f b y

theorem at_iff (code : compile texts = some e) :
    Returns cfg st cx texts after y ↔ ReturnsAt cfg st cx e after y := by
  constructor
  · rintro ⟨ps,parsed,⟨out,run,_⟩,all⟩
    have same := (compile_iff.mpr ⟨_,parsed,rfl⟩).symm.trans code
    cases Option.some.inj same
    exact ⟨⟨_,run⟩,all⟩
  · rintro ⟨⟨out,run⟩,all⟩
    obtain ⟨ps,parsed,rfl⟩ := compile_iff.mp code
    exact ⟨ps,parsed,⟨out,run,(all out).mp run⟩,all⟩

theorem compiled_iff (cfg : Input) (l : compile left = some e) (r : compile right = some f) :
    compare left right = some .equivalent ↔ Equivalent cfg e f := by
  rw [equivalent_iff cfg]
  unfold Same Equivalent
  simp only [at_iff l,at_iff r]

theorem parse_append (l : parse left = some ps) (r : parse right = some qs) :
    parse (left ++ right) = some (ps ++ qs) := by
  obtain ⟨a,here⟩ := parse_iff.mp l
  obtain ⟨b,there⟩ := parse_iff.mp r
  refine parse_iff.mpr ⟨Pipeline.accepted_append a b,?_⟩
  intro p mem
  exact (List.mem_append.mp mem).elim (here p) (there p)

theorem Same.replace (h : Same cfg left right) (first : parse before = some a)
    (last : parse tail = some b) :
    Same cfg (before ++ left ++ tail) (before ++ right ++ tail) := by
  obtain ⟨ps,qs,l,r⟩ := h.accepted
  apply (matches_pipeline cfg (parse_append (parse_append first l) last)
    (parse_append (parse_append first r) last)).mpr
  exact ((matches_pipeline cfg l r).mp h).replace (parse_iff.mp first).1 (parse_iff.mp last).1

theorem Equivalent.identical (h : Equivalent cfg e f) (entry : Entry st cx n x)
    (first : Execution.Derives cfg (.expr st cx e out))
    {second : Out} (last : Execution.Derives cfg (.expr st cx f second)) :
    ∃ (a b : St) (y : Flow.Val), Pipeline.Visible st.val a.val b.val ∧
      out.val = DefaultCall.answer a y ∧ second.val = DefaultCall.answer b y := by
  obtain ⟨a,b,v,view,one,two⟩ := h _ _ _ _ entry
  exact ⟨a,b,v,view,(one.2 _).mp first,(two.2 _).mp last⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.at_iff
#print axioms JsProof.JSCert.Source.Nested.compiled_iff
#print axioms JsProof.JSCert.Source.Nested.parse_append
#print axioms JsProof.JSCert.Source.Nested.Same.replace
#print axioms JsProof.JSCert.Source.Nested.Equivalent.identical
