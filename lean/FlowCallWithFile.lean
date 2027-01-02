import FlowCallWithRun

/-!
The quantified spellings belong to the observation. The script bytes,
mode, parse and initial machine remain the same for every spelling.
For each choice, the complete state is available to a continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Objects.Compound
open Values (Text)
open GeneratorMeta (V key num flag str)
open FunctionResolution (string)
open WithCapture (Memory Store State Chain Record Action ctx data variableSlot)
open WithCaptureComposition (Block Right Models saved inStore inStore_eq load load_eq normal
  normal_eq write write_eq constant constant_eq under under_eq close close_eq capture capture_eq
  call call_eq raise raise_eq with_step with_store with_project returned returned_eq)
open ReturnFlowComposition (follow follow_eq)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking fetching seeing some_bind)
open WithEval (globalScope environment)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open CallWith (lex parse check)
variable {p : CallWith.Program}

def Observed (p : CallWith.Program) :=
  ∀ a b, ∃ t, Trace (run a b p) (seed p) p.required t

theorem observed_iff : Observed p ↔ CallWith.Observed p :=
  ⟨fun all a b => run_iff.mp (all a b),fun all a b => run_iff.mpr (all a b)⟩

theorem check_iff : check p = true ↔ Observed p :=
  CallWith.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ CallWith.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  CallWith.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

theorem Pass.result {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ CallWith.grammar ts = some (p,[]) ∧
      p.actual = p.required ∧ ∀ a b, ∃ t,
        Trace (run a b p) (seed p) p.required t ∧
        ∀ xs u, Trace (run a b p) (seed p) xs u → xs = p.required ∧ u = t := by
  obtain ⟨sloppy,ts,p,lexed,parsed,every⟩ := ok
  refine ⟨sloppy,ts,p,lexed,CallWith.parse_iff.mp parsed,
    of_decide_eq_true (check_iff.mpr every),?_⟩
  intro a b
  obtain ⟨t,ran⟩ := every a b
  exact ⟨t,ran,fun _ _ other => unique other ran⟩

end JsProof.Test262.CallWithComposition
