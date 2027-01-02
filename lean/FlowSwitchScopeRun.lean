import FlowSwitchScopeBlock
import Test262SwitchScopeCheck

/-!
After a switch, assertions run at the root. Each successful read is
logged before the next action. A saved closure alone can recover the
local binding from a completed case block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Datum Text)
open SwitchScope (Store Site Env Addr)
variable {s t : Store} {site : Site} {src : Text} {name : String}
open SwitchScope (V Stmt)
variable {v : V} {r : TryFlow.Result V} {b : SwitchScope.Block}
open SwitchScope (Action Assertion Mode)
variable {a : Action} {as bs : List Action} {out : V} {p : SwitchScope.Program}

def actual : Option String → Code Store Datum
  | none => .read fun s => .done s.outer
  | some name => call name

theorem actual_eq (name : Option String) (s : Store) :
    effect (actual name) s = (SwitchScope.actual s name).map fun v => (v,s) := by
  cases name with
  | none => rfl
  | some => exact call_eq ..

def step : Action → Code Store V
  | .enter b => (evaluate b).bind fun
    | .normal (some v) => .done v
    | _ => .blocked "incomplete switch"
  | .compare p => (actual p.name).bind fun v =>
    insist (Harness.same v p.expected) <|
      .read fun s => .write (s.logged p) (.done .undef)

theorem step_eq (a : Action) (s : Store) : effect (step a) s = a.step s := by
  cases a with
  | enter b =>
    rw [step,sequence,evaluate_eq,Action.step]
    apply continue_eq; rintro ⟨result,t⟩
    cases result with
    | normal slot => cases slot <;> rfl
    | _ => rfl
  | compare p =>
    rw [step,sequence,actual_eq,Action.step]
    cases SwitchScope.actual s p.name with
    | none => rfl
    | some v =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [test]; cases Harness.same v p.expected <;> rfl

theorem step_iff : Trace (step a) s out t ↔ SwitchScope.Step a s out t := by
  rw [Trace,trace_iff,step_eq,SwitchScope.step_iff]

def run : List Action → V → Code Store V
  | [],v => .done v
  | a::rest,_ => (step a).bind (run rest)

theorem run_eq (as : List Action) (v : V) (s : Store) :
    effect (run as v) s = SwitchScope.run as v s := by
  induction as generalizing v s with
  | nil => rfl
  | cons a as ih =>
    rw [run,sequence,step_eq,SwitchScope.run]
    apply continue_eq; rintro ⟨v,t⟩; exact ih v t

theorem run_iff : Trace (run as v) s out t ↔ SwitchScope.Trace as v s out t := by
  rw [Trace,trace_iff,run_eq,SwitchScope.run_iff]

theorem append : Trace (run (as ++ bs) v) s out t ↔
    ∃ value mid, Trace (run as v) s value mid ∧ Trace (run bs value) mid out t := by
  induction as generalizing s v with
  | nil =>
    rw [List.nil_append,run]
    constructor
    · exact fun rest => ⟨_,_,done_iff.mpr ⟨rfl,rfl⟩,rest⟩
    · rintro ⟨value,mid,initial,rest⟩
      obtain ⟨rfl,rfl⟩ := done_iff.mp initial
      exact rest
  | cons a as ih =>
    rw [List.cons_append,run,bind_iff]
    constructor
    · rintro ⟨x,u,first,more⟩
      obtain ⟨y,w,next,last⟩ := ih.mp more
      exact ⟨_,_,bind_iff.mpr ⟨x,u,first,next⟩,last⟩
    · rintro ⟨x,u,front,last⟩
      rw [run,bind_iff] at front
      obtain ⟨y,w,first,next⟩ := front
      exact ⟨_,_,first,ih.mpr ⟨_,_,next,last⟩⟩

def prepare : Mode → Code Store Unit
  | .lexical v => .write {outer := v} (.done ())
  | .bare => .write {outer := .undef} (.done ())
  | .evaluated => .write {outer := .undef} ((capture .global "probeBefore").bind fun _ => .done ())

theorem prepare_eq (mode : Mode) (s : Store) : store (prepare mode) s = some mode.start := by
  cases mode <;> rfl

def execute (p : SwitchScope.Program) := (prepare p.mode).bind fun _ => run p.actions .undef

theorem execute_iff : Trace (execute p) s out t ↔
    SwitchScope.Trace p.actions .undef p.mode.start out t := by
  rw [Trace,trace_iff,execute,resume,prepare_eq,Option.bind_eq_bind,Option.bind_some,
    run_eq,SwitchScope.run_iff]

end JsProof.Test262.SwitchScopeComposition
