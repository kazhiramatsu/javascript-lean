import FlowClassDefaultObserve
import FlowClassDefaultApply
import FlowSeries

/-! Constructor invocations, class bindings, iterator replacement,
    resets and all assertions compose on one machine. The stack
    of bound and derived constructors is handled by the build plan. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear (isolate isolate_eq)

def construct (dest : Option String) (name : String) (args : List V) : Script Unit :=
  .read fun m =>
  fetch (m.lookup name) fun cls =>
  (isolate m.heap (build cls args cls.id)).bind fun r =>
    fetch (save m r.1 r.2 dest) fun t => .write t (.done ())

theorem construct_effect (dest name args m) :
    effect (construct dest name args) m =
      (ClassDefault.make m dest name args).map fun t => ((),t) := by
  rw [construct,effect,ClassDefault.make]
  cases m.lookup name with
  | none => rfl
  | some cls =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,build_effect]
    cases cls.build m.heap args cls.id with
    | none => rfl
    | some r =>
      rcases r with ⟨self,t⟩
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases save m self t dest <;> rfl

def command : Command → Script Unit
  | .define name d => define name d
  | .variable name value => init name value
  | .poison msg => poison msg
  | .reset n => .read fun m =>
    insist (ObjectBox.lookup m.heap "calls").isSome
      (.write {m with heap := put m.heap "calls" (num n)} (.done ()))
  | .construct dest name args => construct dest name args
  | .callError name args => reject name args
  | .observe lhs rhs => compare lhs rhs

theorem command_effect (c m) :
    effect (command c) m = (step m c).map fun t => ((),t) := by
  cases c with
  | define x d => exact define_effect x d m
  | «variable» x v => exact init_effect x v m
  | poison msg => exact poison_effect msg m
  | reset n =>
    rw [command,effect,step,Machine.reset]
    cases (ObjectBox.lookup m.heap "calls").isSome <;> rfl
  | construct dest x args => exact construct_effect dest x args m
  | callError name args => exact reject_effect name args m
  | observe a b => exact compare_effect a b m

theorem command_iff {c m t} :
    Flow.Runs machine (command c) m () t ↔ Step m c t := by
  rw [Flow.Linear.runs_iff,command_effect,← step_iff]
  cases step m c with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def compile := Flow.Series.compile command

theorem compile_effect (cs m) :
    effect (compile cs) m = (execute m cs).map fun t => ((),t) := by
  unfold compile
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [Flow.Series.compile,sequence,command_effect,execute]
    cases step m c with
    | none => rfl
    | some u => exact ih u

def Executed (m : Machine) (cs : List Command) (t : Machine) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile cs) m) (Flow.VM.start (.done ()) t)

theorem executed_iff {m cs t} : Executed m cs t ↔ Trace m cs t := by
  rw [Executed,Flow.Linear.trace_iff,compile_effect,← execute_iff]
  cases execute m cs with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

theorem executed_append {m xs ys t} :
    Executed m (xs ++ ys) t ↔ ∃ u, Executed m xs u ∧ Executed u ys t :=
  Flow.Series.trace_append

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Executed initial p.commands h

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassDefault.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

end JsProof.Test262.ClassDefault.DefaultFlow
