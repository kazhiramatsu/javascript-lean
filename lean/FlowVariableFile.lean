import FlowVariableSteps

/-!
Assignments to an unresolvable member fail before their right-hand side.
With an unresolved identifier as target, evaluating the RHS can throw
first. Preserve the actual thrown value, constructor and final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.VariableComposition
open Objects AssignmentVariable
open Flow.ObjectEffect (lift atomic require require_iff inspect inspect_iff)
open GeneratorMeta (V)
open ObjectBox (World)
open CompoundMissing (thrown)

def failing (strict : Bool) : Fault → Code (Objects.Completion V)
  | .rhs x y => target strict (.binding x) (lift (AssignmentVariable.read strict y))
  | .base x k v => target strict (.member x k) (.done (.normal v))

variable {strict : Bool} {f : Fault} {sys : System} {t : World}
  {r : Objects.Completion V} {p : AssignmentVariable.Program}

theorem failing_iff :
    Flow.Runs sys (failing strict f) initial r t ↔ f.result strict = some (r,t) := by
  cases f with
  | rhs x y =>
    exact target_exact (.binding x) (strict := strict) (atomic (AssignmentVariable.read strict y))
  | base x k v =>
    exact target_exact (.member x k) (strict := strict) (Flow.Effect.Implements.done (Objects.Completion.normal v))

theorem before_rhs {x : String} (fresh : absent x = true) (k : V)
    (right : Code (Objects.Completion V)) :
    Flow.Runs sys (target strict (.member x k) right) initial r t ↔
      thrown initial = (r,t) := by
  have first := missing_read (strict := strict) fresh
  rw [target,Flow.ObjectEffect.assign,Flow.ObjectEffect.next,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,u,resolve,rest⟩
    have step := Flow.Runs.action_iff.mp resolve
    rw [Compound.Property.resolve,receiver,first] at step
    cases step
    cases rest
    rfl
  · intro same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    refine ⟨.throwValue (CompoundEnv.referenceError initial).1,
        (CompoundEnv.referenceError initial).2,Flow.Runs.action_iff.mpr ?_,?_⟩
    · rw [Compound.Property.resolve,receiver,first]
      rfl
    · exact .done

def fault (strict : Bool) (f : Fault) : Code Unit :=
  (require f.fresh).bind fun _ =>
    (failing strict f).bind fun
      | .throwValue e => inspect (fun t => CompoundMissing.observe t e f.expected)
      | _ => .blocked "expected a ReferenceError object"

theorem fault_iff : Flow.Runs sys (fault strict f) initial () t ↔ f.Passed strict t := by
  rw [fault,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,checked,rest⟩
    obtain ⟨fresh,rfl⟩ := require_iff.mp checked
    obtain ⟨r,u,step,report⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨ran,exec⟩ := Fault.failure (strict := strict) fresh
    cases Option.some.inj (ran.symm.trans (failing_iff.mp step))
    obtain ⟨seen,rfl⟩ := inspect_iff.mp report
    exact ⟨fresh,exec,rfl,seen⟩
  · rintro ⟨fresh,_,rfl,seen⟩
    exact ⟨(),_,require_iff.mpr ⟨fresh,rfl⟩,
      Flow.Runs.bind (failing_iff.mpr (Fault.failure (strict := strict) fresh).1)
        (inspect_iff.mpr ⟨seen,rfl⟩)⟩

def program (strict : Bool) : AssignmentVariable.Program → Code Unit
  | .fault test => fault strict test
  | .steps cs => scriptCode cs

def Accepted (strict : Bool) (p : AssignmentVariable.Program) (t : World) : Prop :=
  Flow.VM.Trace (expand strict) (Flow.VM.start (program strict p) initial)
    (Flow.VM.start (.done ()) t)

theorem accepted_iff : Accepted strict p t ↔ Passed strict p t := by
  rw [Accepted,Flow.VM.execution_iff]
  constructor
  · intro ran
    cases p with
    | fault test => exact .fault (fault_iff.mp ran)
    | steps cs =>
      obtain ⟨_,setup,rest⟩ := script_iff.mp ran
      exact .steps setup rest
  · intro ok
    cases ok with
    | fault test => exact fault_iff.mpr test
    | steps setup rest => exact script_iff.mpr ⟨_,setup,rest⟩

theorem run_iff : Accepted strict p t ↔ p.run strict = some t :=
  accepted_iff.trans AssignmentVariable.run_iff.symm

theorem unique {u} (a : Accepted strict p t) (b : Accepted strict p u) : t = u :=
  Option.some.inj ((run_iff.mp a).symm.trans (run_iff.mp b))

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Accepted strict p t

theorem pass_iff {strict src} : Pass strict src ↔ AssignmentVariable.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.VariableComposition
