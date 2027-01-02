import FlowCaseBlockRun
import FlowLexicalInitAccess
import Test262LexicalSwitchCells

/-!
Block declaration instantiation precedes CaseBlockEvaluation. An
unmatched clause leaves its slot reserved. A selected declaration installs
the value once and returns an empty completion. Restore the actual parent
chain while keeping the poststate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalSwitchComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace)
open LexicalInit (Chain Site Store)
open LexicalInitComposition (reserve resolve install access)
open LexicalSwitch (Decl selected entered after)
variable {p : LexicalSwitch.Program} {i : Site} {parent : Chain} {s t : Store}
  {r : TryFlow.Result V}


def test (input b : Bool) : Code Store (Except V Bool) :=
  .done (.ok (selected input b))

def arm (chain : Chain) (d : LexicalSwitch.Decl) : Code Store (TryFlow.Result V) :=
  (resolve chain).bind fun found =>
    fetch found fun site => (install site d.value).bind fun _ => .done (.normal none)

theorem tests (input : Bool) :
    CaseBlockComposition.Tests (test input) (LexicalSwitch.selector input) :=
  fun _ _ => rfl

theorem arms (chain : Chain) :
    CaseBlockComposition.Arms (arm chain) (LexicalSwitch.body chain) := by
  intro d s
  rw [arm,sequence,LexicalInitComposition.resolve_eq,LexicalSwitch.body]
  dsimp only [Bind.bind,Option.bind]
  cases AsyncNamedScope.get chain with
  | none => rfl
  | some i =>
    dsimp only [fetch]
    rw [sequence,store_effect,LexicalInitComposition.install_eq]
    cases LexicalInit.install i d.value s <;> rfl

def clauses (p : LexicalSwitch.Program) (i : Site) (parent : Chain) :=
  CaseBlockComposition.run .undef (test p.input) (arm (p.scope i parent)) p.clauses

theorem clauses_iff : Trace (clauses p i parent) s r t ↔
    CaseBlock.Execution .undef (LexicalSwitch.selector p.input)
      (LexicalSwitch.body (p.scope i parent)) p.clauses s (r,t) :=
  CaseBlockComposition.run_iff (tests p.input) (arms _)

def run (p : LexicalSwitch.Program) (i : Site) (parent : Chain) :
    Code Store LexicalSwitch.Result :=
  (reserve i p.decl.fixed).bind fun _ =>
  (clauses p i parent).bind fun result => .read fun t => .done ⟨parent,t,result⟩

theorem run_eq (p : LexicalSwitch.Program) (i : Site) (parent : Chain) (s : Store) :
    effect (run p i parent) s =
      (LexicalSwitch.run p i parent s).map (fun out => (out,out.state)) := by
  rw [run,sequence,store_effect,reserve,modify_eq]
  dsimp only [Bind.bind,Option.map,Option.bind]
  rw [clauses,sequence,CaseBlockComposition.run_eq (tests _) (arms _),LexicalSwitch.run]
  unfold LexicalSwitch.Program.start
  cases CaseBlock.run .undef (LexicalSwitch.selector p.input)
      (LexicalSwitch.body (p.scope i parent)) p.clauses (LexicalInit.reserve i p.decl.fixed s)
      <;> rfl

theorem run_iff {out : LexicalSwitch.Result} :
    Trace (run p i parent) s out t ↔
      LexicalSwitch.run p i parent s = some out ∧ out.state = t := by
  rw [Trace,trace_iff,run_eq]
  cases LexicalSwitch.run p i parent s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some out =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]
    exact and_congr_right fun h => by cases h; rfl

theorem canonical (p : LexicalSwitch.Program) (i : Site) (parent : Chain) (s : Store) :
    Trace (run p i parent) s ⟨parent,after p i s,.normal (some .undef)⟩ (after p i s) :=
  run_iff.mpr ⟨LexicalSwitch.run_exact ..,rfl⟩

end JsProof.Test262.LexicalSwitchComposition
