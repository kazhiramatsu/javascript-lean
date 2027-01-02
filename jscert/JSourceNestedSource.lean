import JSourceNestedResult

/-!
The public source entry checks the same parser and form as Pipeline.
A nested AST also carries one string per stage, so reject an overlong
source spelling before comparing. All possible typed expression outputs,
including abrupt outcomes, are subject to the result condition.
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

def parse (texts : List String) := if fits texts then Pipe.parse texts else none

theorem parse_iff : parse texts = some ps ↔ Pipe.parse texts = some ps ∧ Names ps := by
  unfold parse
  cases fit : fits texts with
  | false =>
    constructor
    · intro h; cases h
    · rintro ⟨parsed,names⟩
      have bad := (names_iff parsed).mpr names
      rw [fit] at bad
      cases bad
  | true =>
    exact ⟨fun h => ⟨h,(names_iff h).mp fit⟩,fun h => h.1⟩

theorem binding (a : parse texts = some ps) :
    texts = ps.map Package.text ∧
    (∀ p ∈ ps, Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)]) ∧
    (ps ≠ [] → Flow.Verified (Pipe.functions 0 ps) (Pipe.contracts 0 ps)) ∧ Names ps := by
  obtain ⟨parsed,names⟩ := parse_iff.mp a
  have src := Pipe.source_binding parsed
  exact ⟨src.1,src.2,Pipe.verified,names⟩

def Executes (cfg : Input) (st : St) (cx : Ctx) (texts : List String) (post : St) (y : Flow.Val) :=
  ∃ ps, parse texts = some ps ∧ Runs cfg st cx ps post y

def Returns (cfg : Input) (st : St) (cx : Ctx) (texts : List String) (post : St) (y : Flow.Val) :=
  ∃ ps, parse texts = some ps ∧ Runs cfg st cx ps post y ∧
    ∀ out, Execution.Derives cfg (.expr st cx (term ps) out) ↔ out.val = DefaultCall.answer post y

theorem Returns.ran (h : Returns cfg st cx texts after y) : Executes cfg st cx texts after y := by
  obtain ⟨ps,a,run,_⟩ := h
  exact ⟨ps,a,run⟩

theorem Evaluated.returns (h : Evaluated cfg st cx n ps x after) (a : parse texts = some ps) :
    Returns cfg st cx texts after (Pipe.apply ps x) :=
  ⟨ps,a,h.ran,h.all⟩

theorem Evaluated.exact (h : Evaluated cfg st cx n ps x after) (a : parse texts = some ps)
    (other : St) (y : Flow.Val) :
    Executes cfg st cx texts other y ↔ other = after ∧ y = Pipe.apply ps x := by
  constructor
  · rintro ⟨qs,b,run⟩
    have same := Option.some.inj (b.symm.trans a)
    subst qs
    exact (h.iff _ _).mp run
  · exact fun pair => ⟨ps,a,(h.iff _ _).mpr pair⟩

theorem outcome (h : Executes cfg st cx texts after y) (entry : Entry st cx n x)
    (a : parse texts = some ps) :
    y = Pipe.apply ps x ∧ Evaluated cfg st cx n ps x after := by
  obtain ⟨post,seen⟩ := evaluate cfg entry (parse_iff.mp a).2
  obtain ⟨rfl,rfl⟩ := (seen.exact a _ _).mp h
  exact ⟨rfl,seen⟩

theorem returns_iff (cfg : Input) (entry : Entry st cx n x) (texts : List String)
    (after : St) (y : Flow.Val) :
    Returns cfg st cx texts after y ↔ Executes cfg st cx texts after y := by
  refine ⟨Returns.ran,fun h => ?_⟩
  have ⟨ps,a,_⟩ := h
  obtain ⟨rfl,seen⟩ := outcome h entry a
  exact seen.returns a

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.parse_iff
#print axioms JsProof.JSCert.Source.Nested.binding
#print axioms JsProof.JSCert.Source.Nested.Returns.ran
#print axioms JsProof.JSCert.Source.Nested.Evaluated.returns
#print axioms JsProof.JSCert.Source.Nested.Evaluated.exact
#print axioms JsProof.JSCert.Source.Nested.outcome
#print axioms JsProof.JSCert.Source.Nested.returns_iff
