import FlowWithCaptureRun
import Test262WithCapture

/-!
The source selects exactly one of the script and direct-eval modes.
A complete run determines both the resulting observations and the
entire final machine. Legacy clients see only the heap projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open WithCapture (Memory Store State Chain Record Action ctx make data variableSlot)
open GeneratorMeta (V key num flag)
open WithEval (globalScope environment)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open WithCapture (Mode lex read check family)
variable {p : WithCapture.Program} {mode : Mode} {strict : Bool} {src : String}

def Observed (p : WithCapture.Program) :=
  ∃ t, Trace (run p.plan) (seed p.plan) p.expected t

theorem observed_iff : Observed p ↔ WithCapture.Observed p := by
  constructor
  · rintro ⟨t,ran⟩;exact ⟨t.heap,run_iff.mp ⟨t,ran,rfl⟩⟩
  · rintro ⟨h,ok⟩
    obtain ⟨t,ran,_⟩ := run_iff.mpr ok
    exact ⟨t,ran⟩

theorem check_iff : check p = true ↔ Observed p :=
  WithCapture.check_iff.trans observed_iff.symm

def Pass (mode : Mode) (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ read mode ts = some p ∧ Observed p

theorem pass_iff : Pass mode strict src ↔ WithCapture.Pass mode strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read mode ts = some p) (ok : check p = true) :
    Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass mode strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ read mode ts = some p ∧
      family p = mode ∧ check p = true := WithCapture.replay (pass_iff.mp ok)

theorem no_strict (mode src) : ¬Pass mode true src := fun h => nomatch h.1

theorem Pass.result (ok : Pass mode strict src) :
    strict = false ∧ ∃ ts p t, LexedWith lex strict src ts ∧ read mode ts = some p ∧
      family p = mode ∧ Trace (run p.plan) (seed p.plan) p.expected t ∧
      WithCapture.run p.plan = some (p.expected,t.heap) ∧
      ∀ xs u, Trace (run p.plan) (seed p.plan) xs u → xs = p.expected ∧ u = t := by
  obtain ⟨sloppy,ts,p,lexed,parsed,t,ran⟩ := ok
  exact ⟨sloppy,ts,p,t,lexed,parsed,WithCapture.selected parsed,ran,
    run_iff.mp ⟨t,ran,rfl⟩,fun _ _ other => unique other ran⟩

end JsProof.Test262.WithCaptureComposition
