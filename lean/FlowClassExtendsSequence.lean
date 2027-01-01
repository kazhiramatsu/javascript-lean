import FlowClassExtendsSubject
import FlowClassDefaultFile

/-! The left side of a comma expression increments the counter before
    the class binding is read. The declaration and four observations
    then run in that same environment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)
open Flow.Linear renaming sequence → seq_effect
open ClassDefault (Machine)
open ClassDefault.DefaultFlow (Script bump bump_effect)
open Flow.Linear (isolate isolate_eq)

def initial (start : Nat) : Machine :=
  {ClassDefault.initial with heap := put ClassDefault.initial.heap "calls" (num start)}

def comma : Script Unit :=
  .read fun m =>
  (isolate m.heap (bump "calls")).bind fun r =>
  .write {m with heap := r.2} <|
  .read fun u =>
  fetch (ClassDefault.objectId u.heap "C") fun base =>
  fetch (u.lookup "C") fun cls =>
  insist (decide (base = cls.id)) <|
  (isolate u.heap (ClassBuild.BuildFlow.extendsClass base)).bind fun selected =>
  (isolate selected.2 (ClassBuild.BuildFlow.build "D" selected.1)).bind fun created =>
    .write (u.add "D" (.derived created.1 cls .default) created.2) (.done ())

theorem comma_effect (m) :
    effect comma m = (ClassExtends.comma m).map fun t => ((),t) := by
  rw [comma,effect,seq_effect,isolate_eq,bump_effect,ClassExtends.comma]
  cases ClassDefault.increment m.heap "calls" with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,effect]
    cases ClassDefault.objectId h "C" with
    | none => rfl
    | some base =>
      dsimp only [fetch,Option.bind_some]
      cases ({m with heap := h} : Machine).lookup "C" with
      | none => rfl
      | some cls =>
        dsimp only [Option.bind_some]
        cases decide (base = cls.id)
        · rfl
        dsimp only [insist,guard,Option.pure_def]
        rw [ite_eq_left rfl,ite_eq_left rfl]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [seq_effect,isolate_eq,ClassBuild.BuildFlow.extends_effect]
        cases ClassBuild.extendsParent h base with
        | none => rfl
        | some pair =>
          rcases pair with ⟨parent,t⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
          rw [seq_effect,isolate_eq,ClassBuild.BuildFlow.build_effect]
          cases ClassBuild.build t "D" parent <;> rfl

def queries (n : Nat) (label : Values.Text) : List ClassDefault.Command :=
  [.observe (.binding "calls") (.value (num n)),
   .observe (.typeof "D") (.value (.primitive (.text label))),
   .observe (.prototypeOf "D" false) (.binding "C"),
   .observe (.property "C" (key "prototype")) (.prototypeOf "D" true)]

theorem queries_effect (n label m) :
    effect (ClassDefault.DefaultFlow.compile (queries n label)) m =
      (observations m n label).map fun t => ((),t) := by
  rw [ClassDefault.DefaultFlow.compile_effect]
  dsimp only [queries,ClassDefault.execute,ClassDefault.step,observations]
  cases ClassDefault.observe m (.binding "calls") (.value (num n)) with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases ClassDefault.observe a (.typeof "D") (.value (.primitive (.text label))) with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_some]
      cases ClassDefault.observe b (.prototypeOf "D" false) (.binding "C") with
      | none => rfl
      | some c =>
        dsimp only [Option.bind_some]
        cases ClassDefault.observe c (.property "C" (key "prototype")) (.prototypeOf "D" true) <;> rfl

def sequencePlan (want : Nat) (label : Values.Text) : Code Unit :=
  let body := (ClassDefault.DefaultFlow.define "C" (.base .empty)).bind fun _ =>
    comma.bind fun _ => ClassDefault.DefaultFlow.compile (queries want label)
  .read fun h => (isolate {ClassDefault.initial with heap := h} body).bind fun r => .write r.2.heap (.done ())

theorem sequence_effect (start want label) :
    effect (sequencePlan want label) (initial start).heap =
      (ClassExtends.sequence start want label).map fun t => ((),t) := by
  rw [sequencePlan,effect,seq_effect,isolate_eq,seq_effect,ClassDefault.DefaultFlow.define_effect,
    ClassExtends.sequence]
  unfold beginSequence initial
  dsimp only
  cases ({ClassDefault.initial with heap := put ClassDefault.initial.heap "calls" (num start)} : Machine).define "C" (.base .empty) with
  | none => rfl
  | some m =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [seq_effect,comma_effect]
    cases ClassExtends.comma m with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [queries_effect]
      cases observations t want label <;> rfl

end JsProof.Test262.ClassExtends.ExtendsFlow
