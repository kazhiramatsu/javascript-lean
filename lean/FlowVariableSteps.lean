import FlowSeries
import FlowVariableTarget
import FlowObjectAccept

/-!
The first pass allocates the variable bindings. The second pass issues
one request per statement. For a comparison the right expression always
starts with the heap resulting from evaluation of the left expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.VariableComposition
open Objects AssignmentVariable
open ObjectBox (World)
open Flow.ObjectEffect (normal normal_iff require require_iff)
open Flow.Series (compile)

abbrev Code := Flow.Plan World Command Unit
abbrev System := Flow.System World Command Unit

def hoist (c : Command) : Code Unit :=
  Flow.ObjectEffect.prepare (fun h => c.hoist h)

def discard (strict : Bool) (e : AssignmentVariable.Expr) : Code Unit :=
  normal (chain strict e.value e.targets) (fun _ => .done ())

def expand (strict : Bool) : Command → Code Unit
  | .declare _ none => .done ()
  | .declare x (some init) => discard strict (init.assign x)
  | .effect e => discard strict e
  | .compare how a b =>
    normal (chain strict a.value a.targets) fun x =>
      normal (chain strict b.value b.targets) fun y => require (how.accepts x y)

variable {strict : Bool} {sys : System} {h t : World} {c : Command}
  {cs : List Command} {e : AssignmentVariable.Expr}

theorem hoist_iff :
    Flow.Runs sys (compile hoist cs) h () t ↔ Instantiates h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun same => (by cases same; exact .done),fun ok => by cases ok; rfl⟩
  | cons c cs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      exact .next (Flow.ObjectEffect.prepare_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | next first rest =>
        exact ⟨_,Flow.ObjectEffect.prepare_iff.mpr first,ih.mpr rest⟩

theorem discard_iff : Flow.Runs sys (discard strict e) h () t ↔
    ∃ v, e.Evaluated strict h v t := by
  rw [discard,normal_iff]
  constructor
  · rintro ⟨_,_,ev,done⟩
    cases done
    exact ⟨_,evaluated_iff.mp ev⟩
  · rintro ⟨_,ev⟩; exact ⟨_,_,evaluated_iff.mpr ev,.done⟩

theorem command_iff : Flow.Runs sys (expand strict c) h () t ↔ c.Ran strict h t := by
  cases c with
  | declare x init =>
    cases init with
    | none =>
      rw [expand,Flow.Runs.done_iff,Command.Ran]
      exact ⟨fun ok => ok.2.symm,fun eq => ⟨rfl,eq.symm⟩⟩
    | some => exact discard_iff
  | effect => exact discard_iff
  | compare how a b =>
    rw [expand,normal_iff,Command.Ran]
    constructor
    · rintro ⟨_,_,left,rest⟩
      obtain ⟨_,_,right,seen⟩ := normal_iff.mp rest
      obtain ⟨accepted,rfl⟩ := require_iff.mp seen
      exact ⟨_,_,_,evaluated_iff.mp left,evaluated_iff.mp right,accepted⟩
    · rintro ⟨_,_,_,left,right,accepted⟩
      exact ⟨_,_,evaluated_iff.mpr left,normal_iff.mpr
        ⟨_,_,evaluated_iff.mpr right,require_iff.mpr ⟨accepted,rfl⟩⟩⟩

theorem statements_iff :
    Flow.Runs (Flow.plain (expand strict)) (compile Flow.Plan.send cs) h () t ↔
      Steps strict h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun same => (by cases same; exact .done),fun ok => by cases ok; rfl⟩
  | cons c cs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      exact .next (command_iff.mp (Flow.Runs.send_iff.mp head).2) (ih.mp tail)
    · intro ok
      cases ok with
      | next first rest =>
        exact ⟨_,Flow.Runs.send_iff.mpr ⟨trivial,command_iff.mpr first⟩,ih.mpr rest⟩

def scriptCode (cs : List Command) : Code Unit :=
  (compile hoist cs).bind fun _ => compile Flow.Plan.send cs

theorem script_iff :
    Flow.Runs (Flow.plain (expand strict)) (scriptCode cs) h () t ↔
      ∃ mid, Instantiates h cs mid ∧ Steps strict mid cs t := by
  rw [scriptCode,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,b⟩; exact ⟨_,hoist_iff.mp a,statements_iff.mp b⟩
  · rintro ⟨_,a,b⟩; exact ⟨(),_,hoist_iff.mpr a,statements_iff.mpr b⟩

end JsProof.Test262.VariableComposition
