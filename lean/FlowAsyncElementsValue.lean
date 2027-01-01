import FlowAsyncElementsUpdates

/-! The field profile quantifies over all accessor callbacks. The
    narrower async callback checker admits only data or absent reads.
    Enforce that narrower input domain without changing the class VM. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

variable {v : Objects.Value} {env : Fields.Env} {r : Fields.Reference}

def readField (env : Fields.Env) (r : Fields.Reference) : ProgramStep Objects.Value :=
  fetch r.target.id fun i =>
    choose (r.label.resolve env) fun key => PropertyFlow.load i key (fun s => s.nodes.length)

theorem read_field :
    Runs machine (readField env r) h v t ↔ t = h ∧ r.Reads env h v := by
  rw [readField,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨i,found,run⟩
    obtain ⟨key,label,load⟩ := choose_iff.mp run
    obtain ⟨eq,all⟩ := PropertyFlow.load_iff.mp load
    exact ⟨eq,i,key,found,label,all⟩
  · rintro ⟨eq,i,key,found,label,all⟩
    exact ⟨i,found,choose_iff.mpr ⟨key,label,PropertyFlow.load_iff.mpr ⟨eq,all⟩⟩⟩

def expression (narrow : Bool) (env : Fields.Env) : Fields.Expr → ProgramStep Objects.Value
  | .scalar x => choose (x.eval env) .done
  | .read r => if narrow then fetch (r.read env) fun _ => readField env r else readField env r
  | .call i false => Flow.ObjectEffect.normal (call 1 i) fun x => .done (.primitive x)
  | .call i true => Flow.ObjectEffect.normal (resume 1 (.direct i)) fun x =>
      .done (.primitive x.value)

theorem expression_iff {e : Fields.Expr} :
    Runs machine (expression false env e) h v t ↔ Fields.Evaluates env h e v t := by
  constructor
  · intro ran
    cases e with
    | scalar x =>
      obtain ⟨w,found,done⟩ := choose_iff.mp ran
      cases done
      exact .scalar found
    | read =>
      obtain ⟨rfl,ok⟩ := read_field.mp ran
      exact .read ok
    | call i gen =>
      cases gen with
      | false =>
        obtain ⟨x,u,call,done⟩ := Flow.ObjectEffect.normal_iff.mp ran
        cases done
        exact .call ((call_iff _ _).mp call)
      | true =>
        obtain ⟨x,u,next,done⟩ := Flow.ObjectEffect.normal_iff.mp ran
        cases done
        exact .resume ((resume_iff _ _).mp next)
  · intro ok
    cases ok with
    | scalar found => exact choose_iff.mpr ⟨_,found,.done⟩
    | read read => exact read_field.mpr ⟨rfl,read⟩
    | call ok => exact Flow.ObjectEffect.normal_iff.mpr ⟨_,_,(call_iff _ _).mpr ok,.done⟩
    | resume ok => exact Flow.ObjectEffect.normal_iff.mpr ⟨_,_,(resume_iff _ _).mpr ok,.done⟩

theorem At.single {A : Type} {code : ProgramStep A} {x : A} (ok : Runs machine code h x t) :
    At code h (some (x,t)) := by
  intro y u
  rw [Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun run => ok.deterministic run,fun ⟨e,l⟩ => by cases e; cases l; exact ok⟩

theorem expression_exact (e : Fields.Expr) :
    At (expression true env e) h (e.eval env h) := by
  cases e with
  | scalar x => exact At.choose _ fun _ => At.done
  | read r =>
    rw [expression,Fields.Expr.eval]
    apply At.read
    apply At.choose_with
    intro x found
    exact At.single (read_field.mpr ⟨rfl,Fields.Reference.reads found⟩)
  | call i gen =>
    intro a t
    have eq : expression true env (.call i gen) = expression false env (.call i gen) := by
      cases gen <;> rfl
    rw [eq,expression_iff]
    constructor
    · intro success
      cases success with
      | call result => rw [Fields.Expr.eval]; exact following result rfl
      | resume result => rw [Fields.Expr.eval]; exact following result rfl
    · exact Fields.evaluated

end JsProof.Test262.AsyncElementsComposition
