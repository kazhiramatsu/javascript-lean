import FlowLexicalInitAccess
import FlowEvalStrictnessReference
import Test262EvalLexicalCell

/-!
Resolve an address before reading its version. JSCert separates
unresolvable typeof and an uninitialized declarative cell. In ES2025
§13.5.3 a resolvable but uninitialized lexical name throws on either
caller mode. Only the missing-name case returns "undefined".
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalLexicalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store functions)
open EvalLexical (State Declaration Kind enter leave select)
variable {s t u : State} {caller strict direct flag : Bool} {v e : V}
  {d : Declaration} {name : String}


def memory : Projection LexicalInit.Store State :=
  projection State.memory (fun s m => {s with memory := m})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def realm : Projection AnnexEval.State State :=
  projection State.realm (fun s r => {s with realm := r})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def reserve (d : Declaration) : Code State Unit :=
  .read fun s =>
    (memory.lift id (LexicalInitComposition.reserve s.next d.kind.fixed)).bind fun _ =>
      modify fun t => {t with
        next := s.next+1
        active := ⟨d.name,s.next,d.kind.fixed⟩ :: s.active}

theorem reserve_eq (d : Declaration) (s : State) :
    store (reserve d) s = some (enter s d) := by
  rw [reserve,store_read,store_then,lift_store,LexicalInitComposition.reserve,modify_eq];rfl

def raise : Code State EvalResult.Completion := realm.lift id EvalStrictnessComposition.raise

theorem raise_eq (s : State) :
    effect raise s = some (EvalLexical.fail s) := by
  rw [raise,lift_eq,EvalStrictnessComposition.raise_eq];rfl

def observe (strict typeOf : Bool) (name : String) : Code State EvalResult.Completion :=
  .read fun s =>
    (memory.lift id (LexicalInitComposition.access strict (select name s.active) .read)).bind fun
    | .error .unresolvable => if typeOf then .done (.normal (str "undefined")) else raise
    | .error (.temporal _) => raise
    | .error _ => .blocked "unexpected lexical failure"
    | .ok v => insist (!typeOf) (.done (.normal v))

theorem observe_eq (strict typeOf : Bool) (name : String) (s : State) :
    effect (observe strict typeOf name) s = EvalLexical.observe s strict typeOf name := by
  rw [observe,effect,sequence,lift_eq,LexicalInitComposition.access_eq,EvalLexical.observe]
  dsimp only [memory,projection]
  cases LexicalInit.access strict (select name s.active) .read s.memory with
  | none => rfl
  | some result =>
    obtain ⟨status,cells⟩ := result
    cases status with
    | ok value => cases typeOf <;> rfl
    | error reason => cases reason <;> cases typeOf <;> rfl

theorem observe_iff {out} : Trace (observe strict flag name) s out t ↔
    EvalLexical.observe s strict flag name = some (out,t) := by
  rw [Trace,trace_iff,observe_eq]

theorem temporal (d : Declaration) (s : State) (strict : Bool) :
    let t := enter s d
    Trace (reserve d) s () t ∧
      Trace (LexicalInitComposition.access strict (select d.name t.active) .read)
        t.memory (.error (.temporal s.next)) t.memory ∧
      Trace (observe strict true d.name) t (EvalLexical.fail t).1 (EvalLexical.fail t).2 :=
  ⟨store_trace.mpr (reserve_eq ..),LexicalInitComposition.access_iff.mpr
    (EvalLexical.temporal s d strict),observe_iff.mpr (EvalLexical.typeOf_tdz s d strict)⟩

theorem absent (miss : AsyncNamedScope.get (select name s.active) = none) (strict : Bool) :
    Trace (observe strict true name) s (.normal (str "undefined")) s ∧
      Trace (observe strict false name) s (EvalLexical.fail s).1 (EvalLexical.fail s).2 :=
  ⟨observe_iff.mpr (EvalLexical.typeOf_missing strict miss).1,
    observe_iff.mpr (EvalLexical.typeOf_missing strict miss).2⟩

end JsProof.Test262.EvalLexicalComposition
