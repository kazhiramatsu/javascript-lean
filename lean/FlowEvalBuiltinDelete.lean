import FlowEvalBuiltinAccess
import FlowTryDeleteBinding

/-!
Deletion removes the configurable own length. The inherited read
resolves Function.prototype.length at the next depth, and a missing
or undefined value cannot match this observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

theorem guard_iff {A : Type} {a : Code Store A} {v : A} {yes : Prop} [Decidable yes] :
    Trace (require yes a) h v t ↔ yes ∧ Trace a h v t :=
  Flow.VM.execution_iff.trans (require_iff.trans (and_congr_right fun _ =>
    Flow.VM.execution_iff.symm))

def has (expected : Bool) (next : Action) : Action := .read fun h =>
  require ((world h).has evalId lengthKey = some expected) next

theorem has_iff {expected next} :
    Trace (has expected next) h () t ↔
      (world h).has evalId lengthKey = some expected ∧ Trace next h () t := by
  rw [has,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,require_iff,
    ← Flow.VM.execution_iff]

def remove (strict : Bool) : Code Store (Objects.Completion Bool) :=
  (Flow.OrdinaryAccess.remove evalId lengthKey).bind fun out =>
    .read fun h => .done (Objects.Deletion.enforce strict (out,h)).1

theorem remove_eq (strict) (h : Store) :
    effect (remove strict) h = (Objects.Deletion.remove h evalId lengthKey).map
      (Objects.Deletion.enforce strict) := by
  rw [remove,sequence,TryDeleteComposition.remove_eq]
  cases Objects.Deletion.remove h evalId lengthKey with
  | none => rfl
  | some pair =>
    rcases pair with ⟨((_|_)|_|_),u⟩ <;> rfl

def deletion (call : Calls Unit) (strict before after : Bool) : Action :=
  has before <| ((remove strict).bind fun out =>
    require (out = .normal true) (.done ())).bind fun _ =>
      has after <| require (num 0 ≠ .undef) (read call evalId lengthKey 2 (num 0))

theorem deletion_iff {before after} :
    Trace (deletion call strict before after) initial () t ↔
      before = true ∧ after = false ∧ t = shortened := by
  obtain ⟨gone,no,get⟩ := EvalBuiltin.delete_then_lookup call strict
  have erased : Trace (remove strict) initial (.normal true) shortened := by
    rw [Trace,trace_iff,remove_eq]; exact gone
  have yes := EvalBuiltin.realm.2.2.2.2.2.1
  rw [deletion,has_iff,then_iff]
  constructor
  · rintro ⟨first,m,removed,tail⟩
    cases (unique (checked.mp removed) erased).2
    obtain ⟨last,_,got⟩ := (has_iff.trans
      (and_congr_right fun _ => guard_iff)).mp tail
    exact ⟨Option.some.inj (first.symm.trans yes),Option.some.inj (last.symm.trans no),
      (unique got (read_iff.mpr get)).2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨yes,_,checked.mpr erased,has_iff.mpr ⟨no,guard_iff.mpr
      ⟨by decide +kernel,read_iff.mpr get⟩⟩⟩

end JsProof.Test262.EvalBuiltinComposition
