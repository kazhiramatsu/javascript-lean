import FlowVariableHoistRun

/-!
The empty variable object is shared by instantiation, probes and
execution. The accepted completion uniquely determines its final
store, including declarations in unreached code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableHoistComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open GeneratorMeta (V key)
open ReturnFlowComposition (follow follow_eq)
open FunctionResolutionComposition (Statement self self_eq fill fill_eq)
open TryFlowComposition (protect protect_eq Implements)
open VariableHoist (Layout declarations slot allocate reference failure Mode)
variable {p : VariableHoist.Program} {mode : Mode} {g t : Object} {checks : List (List Key)}

open VariableHoist (allowed read check)
open AsyncFromSync (lexAll)

def run : VariableHoist.Program → Statement
  | .script cases body => early cases body
  | .delayed first name last => delayed first name last

def final : VariableHoist.Program → Object
  | .script _ body => allocate false (declarations body)
  | .delayed _ name _ => allocate true [key name]

def result : VariableHoist.Program → TryFlow.Result V
  | .script _ body => .normal (slot body)
  | .delayed .. => .normal (some .undef)

def Observed (p : VariableHoist.Program) := Trace (run p) {} (result p) (final p)

theorem observed_iff : Observed p ↔ VariableHoist.Observed p := by
  cases p with
  | script cases body =>
    rw [Observed,run,early_iff]
    exact ⟨fun ok => ⟨ok.1,VariableHoist.no_effect body _⟩,fun old => ⟨old.1,rfl,rfl⟩⟩
  | delayed first name last =>
    rw [Observed,run,delayed_iff]
    exact ⟨fun h => ⟨h.1,rfl,(VariableHoist.during_eval name).1,
      (VariableHoist.during_eval name).2,h.2⟩,fun h => ⟨h.1,h.2.2.2.2⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  VariableHoist.check_iff.trans observed_iff.symm

theorem subsequent {A : Type} (ok : Observed p) (tail : TryFlow.Result V → Code Object A) :
    effect ((run p).bind tail) {} = effect (tail (result p)) (final p) := by
  rw [sequence,trace_iff.mp ok];rfl

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧ ∃ ts p, LexedWith lexAll strict source ts ∧
    read mode ts = some p ∧ Observed p

theorem pass_iff {strict source} : Pass mode strict source ↔ VariableHoist.Pass mode strict source :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨?_,ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧ check p = true := by
  obtain ⟨permitted,ts,p,lexed,parsed,observed⟩ := ok
  refine ⟨?_,ts,p,lexed,parsed,check_iff.mpr observed⟩
  intro h
  subst strict
  exact of_decide_eq_true permitted

theorem no_strict_eval (source) : ¬Pass .sloppy true source := by
  intro bad
  cases (replay bad).1 rfl

end JsProof.Test262.VariableHoistComposition
