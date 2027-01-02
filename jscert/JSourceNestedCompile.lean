import JSourceNestedPrivate

/-!
The source compiler yields a single expression. Soundness and completeness
refer directly to its JSCert judgments. Injectivity follows by recovering
the original strings from a run on the initial heap.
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

def compile (texts : List String) : Option (E .t_expr) := (parse texts).map term

theorem compile_iff :
    compile texts = some e ↔ ∃ ps, parse texts = some ps ∧ term ps = e :=
  Option.map_eq_some_iff

theorem source_iff (code : compile texts = some e) :
    Executes cfg st cx texts after y ↔
      ∃ out, Execution.Derives cfg (.expr st cx e out) ∧ out.val = DefaultCall.answer after y := by
  obtain ⟨ps,parsed,rfl⟩ := compile_iff.mp code
  constructor
  · rintro ⟨qs,also,run⟩
    have same := Option.some.inj (also.symm.trans parsed)
    subst qs
    exact run
  · exact fun ran => ⟨ps,parsed,ran⟩

theorem total (cfg : Input) (entry : Entry st cx n x) (code : compile texts = some e) :
    ∃ (post : St) (y : Flow.Val), Executes cfg st cx texts post y ∧
      (∀ out, Execution.Derives cfg (.expr st cx e out) ↔ out.val = DefaultCall.answer post y) ∧
      Evaluation cfg st cx e.val post (.val y) ∧
      Pipeline.Prior st.val post.val ∧ Allocation post.val (n + 5 * texts.length) := by
  obtain ⟨ps,parsed,rfl⟩ := compile_iff.mp code
  obtain ⟨post,seen⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  refine ⟨post,_,(seen.returns parsed).ran,seen.all,seen.read,seen.prior,?_⟩
  rw [(binding parsed).1,List.length_map]
  exact seen.counter

theorem compile_injective (cfg : Input) (l : compile left = some e) (r : compile right = some e) :
    left = right := by
  obtain ⟨_,alloc⟩ := Pipe.basis.state.allocation
  have entry := enter Pipe.basis alloc (x := .undef) (.primitive .undef)
  obtain ⟨post,y,a,_⟩ := total cfg entry l
  have b := (source_iff r).mpr ((source_iff l).mp a)
  exact (whole_state_iff entry a b).mp rfl

theorem direct (cfg : Input) (entry : Entry st cx n x) (parsed : parse texts = some ps)
    (code : compile texts = some e) (checked : Bool) (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Pipeline.machine ps checked) (Pipeline.run ps .undef x) s q t ↔
      ∃ (out : Out) (post : St) (y : Flow.Val),
        Execution.Derives cfg (.expr st cx e out) ∧ out.val = DefaultCall.answer post y ∧
        q = .ok y ∧ t = s := by
  rw [flow_iff cfg entry parsed]
  constructor
  · rintro ⟨post,y,ran,rfl,rfl⟩
    obtain ⟨out,run,answer⟩ := (source_iff code).mp ran
    exact ⟨out,post,y,run,answer,rfl,rfl⟩
  · rintro ⟨out,post,y,run,answer,rfl,rfl⟩
    exact ⟨post,y,(source_iff code).mpr ⟨out,run,answer⟩,rfl,rfl⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.compile_iff
#print axioms JsProof.JSCert.Source.Nested.source_iff
#print axioms JsProof.JSCert.Source.Nested.total
#print axioms JsProof.JSCert.Source.Nested.compile_injective
#print axioms JsProof.JSCert.Source.Nested.direct
