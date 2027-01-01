import FlowAsyncElementsStore

/-! The async checker permits only present data reads and existing
    writable own properties. Keep these domain checks when using the
    class VM, whose ordinary read and write laws are more general. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.WithProperties
variable {h t u : Store}

def domain (h : Store) : WithProperties.Step → Bool
  | .same left right => (left.read h).isSome && (right.eval h).isSome
  | .write r v => (r.write v h).isSome
  | .standard _ | .probe _ => true

def command (cmd : WithProperties.Step) : ProgramStep Unit :=
  .read fun h => require (domain h cmd) (PropertyFlow.command 12 cmd)

theorem in_domain {cmd : WithProperties.Step}
    (ok : WithProperties.advance (applyCode 12) h cmd = some t) : domain h cmd = true := by
  cases cmd with
  | write => exact (Fields.is_some _).mpr ⟨_,ok⟩
  | same =>
    rw [WithProperties.advance] at ok
    obtain ⟨_,l,rest⟩ := Fields.splitBind ok
    obtain ⟨_,r,_⟩ := Fields.splitBind rest
    exact (Bool.and_eq_true _ _).mpr ⟨(Fields.is_some _).mpr ⟨_,l⟩,(Fields.is_some _).mpr ⟨_,r⟩⟩
  | _ => rfl

theorem probe_available {r : WithProperties.Request}
    (ok : WithProperties.Verified r h t) : ∃ u, verify r h = some u := by
  obtain ⟨i,old,test,found,expect,selected,_,_,probe⟩ := ok
  obtain ⟨o,_,_,_,node,own,_⟩ := probe PropertyFlow.hostile
  refine ⟨trip h i o (.string r.key) old test r.enumerable,?_⟩
  unfold verify
  apply following found
  apply following node
  apply following own
  apply following selected
  have enumEq : (r.enumerable == r.enumerable) = true := by cases r.enumerable <;> rfl
  rw [expect,enumEq]
  rfl

theorem available {cmd : WithProperties.Step}
    (allowed : domain h cmd = true) (ok : WithProperties.Executes (applyCode 12) h cmd t) :
    ∃ u, WithProperties.advance (applyCode 12) h cmd = some u := by
  cases ok with
  | standard obs pass =>
    refine ⟨t,?_⟩
    rw [WithProperties.advance,obs]
    simp only [Option.bind_eq_bind,Option.bind_some,(Observation.accepts_iff _).mpr pass]
    rfl
  | probe verified => exact probe_available verified
  | write => exact (Fields.is_some _).mp allowed
  | @same left right v l r =>
    obtain ⟨hasLeft,hasRight⟩ := (Bool.and_eq_true _ _).mp allowed
    obtain ⟨x,xread⟩ := (Fields.is_some _).mp hasLeft
    obtain ⟨y,yread⟩ := (Fields.is_some _).mp hasRight
    have xeq : x = v := ((PropertyFlow.read_iff.mpr ⟨rfl,Reference.reads xread⟩).deterministic
      (PropertyFlow.read_iff.mpr ⟨rfl,l⟩)).1
    have yeq : y = v := ((PropertyFlow.right_iff.mpr ⟨rfl,Right.yields yread⟩).deterministic
      (PropertyFlow.right_iff.mpr ⟨rfl,r⟩)).1
    subst x
    subst y
    refine ⟨h,?_⟩
    rw [WithProperties.advance,xread]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [yread,Option.bind_some,(Properties.same_iff v v).mpr rfl]
    rfl

theorem command_iff {cmd : WithProperties.Step} :
    Updates (command cmd) h (WithProperties.advance (applyCode 12) h cmd) := by
  intro t
  rw [command,Runs.read_iff,require]
  split
  next ok =>
    constructor
    · intro run
      obtain ⟨u,found⟩ := available ok (PropertyFlow.command_iff.mp run)
      have same := run.deterministic (PropertyFlow.command_iff.mpr (advance_sound found))
      exact found.trans (congrArg some same.2.symm)
    · intro result
      exact PropertyFlow.command_iff.mpr (advance_sound result)
  next bad => exact ⟨fun h => (by cases h),fun done => False.elim (bad (in_domain done))⟩

def sequence (steps : List WithProperties.Step) := Flow.Series.compile command steps

theorem sequence_iff {steps : List WithProperties.Step} :
    Updates (sequence steps) h (execute (applyCode 12) h steps) := by
  intro t
  induction steps generalizing h with
  | nil => rw [sequence,Flow.Series.empty,execute,Option.some.injEq]
  | cons x xs ih =>
    rw [sequence,Flow.Series.cons,execute]
    constructor
    · rintro ⟨_,first,rest⟩
      rw [command_iff.mp first]
      exact ih.mp rest
    · intro ok
      obtain ⟨u,first,tail⟩ := Fields.splitBind ok
      exact ⟨u,command_iff.mpr first,ih.mpr tail⟩

theorem sequence_append {xs ys : List WithProperties.Step} :
    Runs machine (sequence (xs ++ ys)) h () t ↔
      ∃ mid, Runs machine (sequence xs) h () mid ∧ Runs machine (sequence ys) mid () t :=
  Flow.Series.append

end JsProof.Test262.AsyncElementsComposition
