import FlowAsyncElementsRestore
import FlowAsyncElementsCommand

/-! Enter the restored method with its actual receiver. Creating a
    generator allocates a suspended activation. Record the completion
    heap separately until the await-return reaction runs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Entry Return)
open Classes.Generators (transition status frame)
variable {h t u : Store}

def activation (h : Store) (id : ObjectId) : Option Activation :=
  match status h id with
  | some (.suspendedStart a) => some a
  | _ => none

theorem activation_iff {id : ObjectId} {a : Activation} :
    activation h id = some a ↔ status h id = some (.suspendedStart a) := by
  rw [activation]
  cases status h id with
  | none => constructor <;> intro bad <;> cases bad
  | some state =>
    cases state <;> constructor <;> intro ok <;> cases ok <;> rfl

def enter (e : Entry) : ProgramStep Return :=
  if e.generator then
    (generator e.call).bind fun id => .read fun made =>
      choose (activation made id) fun a => require a.body.yields.isEmpty <|
        .write (transition made id .executing) <|
          Flow.ObjectEffect.normal (body 12 (frame a) a.body.finish) fun x =>
            .read fun now => .done ⟨x,now,transition now id .completed⟩
  else
    Flow.ObjectEffect.normal (call 12 e.call) fun x =>
      .read fun now => .done ⟨x,now,now⟩

theorem enter_iff {e : Entry} {r : Return} :
    Runs machine (enter e) h r t ↔ e.Entered (applyCode 12) h r ∧ t = r.now := by
  rw [enter,AsyncElements.Entry.Entered]
  split
  · rw [Runs.bind_iff]
    constructor
    · rintro ⟨id,made,start,rest⟩
      rw [Runs.read_iff,choose_iff] at rest
      obtain ⟨a,found,code⟩ := rest
      rw [require] at code
      split at code
      next valid =>
        rw [Runs.write_iff,Flow.ObjectEffect.normal_iff] at code
        obtain ⟨x,now,computed,last⟩ := code
        rw [Runs.read_iff,Runs.done_iff] at last
        obtain ⟨rfl,rfl⟩ := last
        exact ⟨⟨id,made,a,(generator_iff _).mp start,activation_iff.mp found,
          List.isEmpty_iff.mp valid,(body_iff (calls 12) _ _).mp computed,rfl⟩,rfl⟩
      · cases code
    · rintro ⟨⟨id,made,a,start,found,clear,computed,pending⟩,rfl⟩
      refine ⟨id,made,(generator_iff _).mpr start,.read (choose_iff.mpr
        ⟨a,activation_iff.mpr found,?_⟩)⟩
      rw [require,ite_eq_left (List.isEmpty_iff.mpr clear),Runs.write_iff,
        Flow.ObjectEffect.normal_iff]
      refine ⟨r.value,r.now,(body_iff (calls 12) _ _).mpr computed,?_⟩
      rw [Runs.read_iff,Runs.done_iff,← pending]
      exact ⟨rfl,rfl⟩
  · rw [Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨x,now,called,rest⟩
      rw [Runs.read_iff,Runs.done_iff] at rest
      obtain ⟨rfl,rfl⟩ := rest
      exact ⟨⟨(call_iff _ _).mp called,rfl⟩,rfl⟩
    · rintro ⟨⟨called,ready⟩,rfl⟩
      refine ⟨r.value,r.now,(call_iff _ _).mpr called,?_⟩
      rw [Runs.read_iff,Runs.done_iff]
      exact ⟨by cases r; cases ready; rfl,rfl⟩

def before (e : Entry) : ProgramStep Return :=
  (sequence e.setup.tail).bind fun _ => (restore e).bind fun _ => enter e

theorem before_iff {e : Entry} {r : Return} :
    Runs machine (before e) h r t ↔ ∃ seen restored,
      WithProperties.execute (applyCode 12) h e.setup.tail = some seen ∧
      e.restore seen = some restored ∧ e.Entered (applyCode 12) restored r ∧ t = r.now := by
  rw [before,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,seen,first,rest⟩
    obtain ⟨⟨⟩,mid,probe,run⟩ := Runs.bind_iff.mp rest
    exact ⟨seen,mid,sequence_iff.mp first,(restore_exact _).mp probe,enter_iff.mp run⟩
  · rintro ⟨seen,mid,first,probe,call⟩
    exact ⟨(),_,sequence_iff.mpr first,
      Runs.bind_iff.mpr ⟨(),_,(restore_exact _).mpr probe,enter_iff.mpr call⟩⟩

end JsProof.Test262.AsyncElementsComposition
