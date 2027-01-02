import FlowAnnexClosureSetup
import Test262AnnexClosureBody

/-!
Store the old lexical value in initialBV, mutate the lexical cell, and
then write currentBV. The two global writes must be admitted by the
ordinary data descriptors. Return uses the function table of the
previously resolved callee, even if the first write replaced its alias.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexClosure (Cells globals Target updated environment)
open AnnexEvalComposition (overwrite overwrite_eq invoke invoke_eq)
variable {dest : Target} {s t : Cells}

def copy (name : String) (record : Cells → V → Cells) : Code Cells Unit :=
  .read fun s =>
    (isolate (globals s) (overwrite name s.lexical)).bind fun out =>
      let t := record s s.lexical
      insist (decide (globals t = out.2)) (.write t (.done ()))

def initial := copy "initialBV" fun s x => {s with initial := x}
def current := copy "currentBV" fun s x => {s with current := x}
def replace (x : V) : Code Cells Unit := Flow.Linear.modify fun s => {s with lexical := x}

theorem first_write (s : Cells) : store initial s = some {s with initial := s.lexical} := by
  rw [initial,copy,store_read,store_bind,isolate_eq,store_effect,overwrite_eq,
    AnnexClosure.concrete_first]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [decide_eq_true rfl]
  rfl

theorem last_write (s : Cells) : store current s = some {s with current := s.lexical} := by
  rw [current,copy,store_read,store_bind,isolate_eq,store_effect,overwrite_eq,
    AnnexClosure.concrete_last]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [decide_eq_true rfl]
  rfl

theorem separate (s : Cells) (v : V) :
    Trace (replace v) s () {s with lexical := v} ∧
    globals {s with lexical := v} = globals s :=
  ⟨trace_iff.mpr rfl,rfl⟩

def body (r : State) (f assigned : V) : Code Cells V :=
  initial.bind fun _ =>
    (replace assigned).bind fun _ =>
      current.bind fun _ =>
        (isolate r (invoke f)).bind fun out => .done out.1

theorem body_eq (p : Closure) (dest : Target) (s : Cells) :
    effect (body (environment p dest) p.self p.assigned) s = some (p.output,updated p s) := by
  have code : AnnexEval.invoke (environment p dest) p.self = some p.output := by
    cases dest with
    | original => exact AnnexClosure.returnLiteral p
    | _ => exact AnnexClosure.survives p
  rw [body,resume,first_write]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,replace,modify_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,last_write]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,isolate_eq,invoke_eq,code]
  rfl

theorem body_iff :
    Trace (body (environment p dest) p.self p.assigned) s v t ↔
      ReturnFlow.Invocation .undef (AnnexClosure.body p) s (.ok v) t := by
  rw [Trace,trace_iff,body_eq,← ReturnFlow.invoke_iff,
    ReturnFlow.invoke_iff.mpr (AnnexClosure.invokes p s),Option.some.injEq,
    Option.some.injEq]
  constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.AnnexClosureComposition
