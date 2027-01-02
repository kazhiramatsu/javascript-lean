import JModelLiteralStatic
import JModelLiteralReceiver
import JModelLiteralTriple
import JModelLiteralSpecial
import JModelLiteralPromise
import Test262LiteralMethod

/-!
The mode check runs before any allocation. Each accepted result exposes
the Script completion, exact probes and the final realm. The strict
directive's value survives declarations with empty completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine

def lower (mode : Bool) : LiteralMethod.Program → Task Report
  | .staticBlock b => staticBlock b
  | .shorthand x n expected => short x n expected
  | .label n => literalKey "yield" n
  | .closure n => closureExpression n
  | .detached gen directive global => detached mode gen directive global
  | .parameters gen x y z => triple mode gen x y z
  | .construct => constructMethod mode
  | .yieldParameter usesDefault v x => parameterCall mode usesDefault v x
  | .special a b x y => special mode a b x y
  | .promise => promise mode

theorem evaluation (mode : Bool) (p : LiteralMethod.Program) :
    effect (lower mode p) initial = (LiteralMethod.evaluate mode p).map packed := by
  cases p with
  | staticBlock => exact static_eq _
  | shorthand => exact short_eq _ _ _
  | label => exact literal_eq _ _
  | closure => exact closure_eq _
  | detached => exact detached_eq _ _ _ _
  | parameters => exact triple_eq _ _ _ _ _
  | construct => exact construct_eq _
  | yieldParameter => exact parameter_eq _ _ _ _
  | special => exact special_eq _ _ _ _ _
  | promise => exact promise_eq _

def program (mode : Bool) (p : LiteralMethod.Program) : Task Report :=
  insist (p.valid mode) <|
    (lower mode p).bind fun r => (verify r.probes).bind fun log => .done {r with probes := log}

variable {mode : Bool} {p : LiteralMethod.Program} {r : Report} {t : Store} {src : String}

theorem evaluated : Ends (lower mode p) initial r t ↔
    LiteralMethod.evaluate mode p = some r ∧ t = r.heap := by
  rw [relation,runs_iff,evaluation]
  cases LiteralMethod.evaluate mode p with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | some =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; rfl

theorem run_iff : Ends (program mode p) initial r t ↔
    LiteralMethod.Runs mode p r ∧ t = r.heap := by
  rw [program,AsyncMachine.checked,AsyncMachine.bind]
  constructor
  · rintro ⟨valid,_,_,before,tail⟩
    obtain ⟨ok,rfl⟩ := evaluated.mp before
    obtain ⟨_,_,seen,last⟩ := AsyncMachine.bind.mp tail
    obtain ⟨tests,rfl,eq⟩ := sequence_checks.mp seen
    cases relation.mp last
    exact ⟨⟨valid,ok,tests⟩,eq.symm⟩
  · rintro ⟨⟨valid,ok,tests⟩,rfl⟩
    exact ⟨valid,r,r.heap,evaluated.mpr ⟨ok,rfl⟩,AsyncMachine.bind.mpr
      ⟨r.probes,r.heap,sequence_checks.mpr ⟨tests,rfl,rfl⟩,relation.mpr .done⟩⟩

def finishScript (mode : Bool) (p : LiteralMethod.Program) :=
  (program mode p).bind fun r => Flow.Plan.done (r.completion mode)

theorem finished {c : Objects.Completion V} :
    Ends (finishScript mode p) initial c t ↔ ∃ r,
      LiteralMethod.Runs mode p r ∧ t = r.heap ∧ c = r.completion mode := by
  rw [finishScript,AsyncMachine.bind]
  constructor
  · rintro ⟨r,_,ran,last⟩
    cases relation.mp last
    exact ⟨_,(run_iff.mp ran).1,(run_iff.mp ran).2,rfl⟩
  · rintro ⟨r,ran,rfl,rfl⟩
    exact ⟨_,_,run_iff.mpr ⟨ran,rfl⟩,relation.mpr .done⟩

theorem rejected (loose : p.looseOnly = true) : ¬ Ends (program true p) initial r t := by
  intro ran
  have valid := (run_iff.mp ran).1.1
  rw [reserved p loose] at valid
  cases valid

theorem file :
    Accepted machine initial LiteralMethod.lex LiteralMethod.parse mode src
      (fun p => ∃ r t, Ends (program mode p) initial r t) ↔
      LiteralMethod.Pass mode src := by
  rw [accepted_iff,LiteralMethod.Pass]
  constructor
  · rintro ⟨ts,p,lexed,parsed,r,_,steps⟩
    exact ⟨ts,p,r,lexed,parsed,(run_iff.mp steps).1⟩
  · rintro ⟨ts,p,r,lexed,parsed,steps⟩
    exact ⟨ts,p,lexed,parsed,r,r.heap,run_iff.mpr ⟨steps,rfl⟩⟩

end JsProof.JSCert.Registered.LiteralPlan
