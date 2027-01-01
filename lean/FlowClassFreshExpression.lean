import FlowClassFreshInvoke

/-! Expressions may produce a normal value, an exceptional completion, or
    no transition for an unsupported target. Bindings accept only values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {s t : World} {v : V} {a : Fresh.Expr} {f : Option Fresh.Factory}

def wrap (op : Task V) : AnswerStep :=
  op.bind fun x => .done (.normal x)

theorem wrap_iff {op : Task V} {g : Flow.Effect.Step World V}
    (action : Implements machine op g) :
    Implements machine (wrap op) (fun w => do
      let (v,next) ← g w
      return (.normal v,next)) :=
  then_iff action (g := fun v w => some (Objects.Completion.normal v,w))
    (fun _ => Implements.done _)

def expression (f : Option Fresh.Factory) : Fresh.Expr → AnswerStep
  | .atom x => wrap (atom x)
  | .member x key => asObject x fun id => readValue id key
  | .invoke q => invoke q
  | .factory name => choose f fun b =>
    if b.name == name then wrap (factory b) else .blocked "unknown factory"

theorem expression_iff (f : Option Fresh.Factory) (a : Fresh.Expr) :
    Implements machine (expression f a) (fun s => a.eval f s) := by
  intro w out t
  cases a with
  | atom x => exact wrap_iff (atom_iff x)
  | member x key =>
    exact asObject_iff (f := fun id w => do return (.normal (← getValue w id key),w))
      x (fun id => readValue_iff id key)
  | invoke q => exact invoke_iff q
  | factory name =>
    cases f with
    | none => exact Implements.blocked _
    | some b =>
      dsimp only [expression,choose,Expr.eval,guard]
      cases b.name == name with
      | false => exact Implements.blocked _
      | true => exact wrap_iff (factory_iff b)

def value (f : Option Fresh.Factory) (x : Fresh.Expr) : Task V :=
  (expression f x).bind fun
    | .normal v => .done v
    | _ => .blocked "expected normal completion"

theorem value_iff : Runs machine (value f a) s v t ↔ a.eval f s = some (.normal v,t) := by
  rw [value,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,read,last⟩
    cases out <;> cases last
    exact (expression_iff _ _).mp read
  · intro ok
    exact ⟨_,_,(expression_iff _ _).mpr ok,.done⟩

end JsProof.Test262.Classes.FreshFlow
