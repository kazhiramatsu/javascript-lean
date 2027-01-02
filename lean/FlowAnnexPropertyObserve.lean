import FlowAnnexPropertyPublish
import FlowAnnexEvalAction
import Test262AnnexPropertyRun

/-!
The optional final probe reads the global again after eval. It first
checks the type of the value that is now there, then independently
checks the descriptor using the function returned by publication.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open AnnexEvalComposition (get get_eq evaluate evaluate_eq)
open AnnexProperty (Request Finished additional)
variable {lit : Literal} {r : Request}

def observe (lit : Literal) : Code State Unit :=
  (get .global .f).bind fun actual => insist (Properties.same actual lit.value) (.done ())

theorem observe_iff :
    Trace (observe lit) s () t ↔ AnnexEval.get s .global .f = some lit.value ∧ s = t := by
  rw [Trace,store_trace,observe,store_bind,get_eq]
  cases AnnexEval.get s .global .f with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some actual =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Option.some.injEq,← Properties.same_iff]
    cases Properties.same actual lit.value with
    | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | true => exact ⟨fun h => ⟨rfl,Option.some.inj h⟩,fun h => congrArg some h.2⟩

def finish (r : Request) (v : V) : Code State Unit :=
  match r.initial.prior,r.last with
  | false,none => .done ()
  | true,some lit =>
    (get .global .f).bind fun found =>
      (evaluate found .functionType).bind fun tag =>
        insist (Properties.same tag lit.value) (probe r.initial.flags false v)
  | _,_ => .blocked "final assertion shape mismatch"

theorem finish_iff : Trace (finish r v) s () t ↔ Finished v s r t := by
  rw [Trace,store_trace,← AnnexProperty.finish_iff]
  suffices store (finish r v) s = AnnexProperty.finish r v s by rw [this]
  rw [finish,AnnexProperty.finish]
  cases r.initial.prior <;> cases r.last <;> try rfl
  dsimp only
  rw [store_bind,get_eq]
  cases AnnexEval.get s .global .f with
  | none => rfl
  | some found =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,evaluate_eq]
    cases AnnexEval.evaluate s found .functionType with
    | none => rfl
    | some tag =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [store_test,probe_eq];rfl

def alternate (form : Form) : Code State Unit :=
  .read fun s => insist (decide (s.globals.own (key "_f") = additional form)) (.done ())

theorem alternate_iff :
    Trace (alternate form) s () t ↔
      s.globals.own (key "_f") = additional form ∧ s = t := by
  rw [Trace,store_trace,alternate,store_read,gate]
  by_cases ok : s.globals.own (key "_f") = additional form
  · rw [AnnexProperty.permit ok]
    exact ⟨fun h => ⟨ok,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  · unfold guard
    rw [ite_eq_right ok]
    exact ⟨(fun h => nomatch h),fun h => False.elim (ok h.1)⟩

end JsProof.Test262.AnnexPropertyComposition
