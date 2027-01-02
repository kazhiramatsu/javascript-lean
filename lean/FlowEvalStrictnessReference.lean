import FlowEvalObject
import FlowAnnexEvalPublication
import Test262EvalStrictnessState

/-!
Unresolvable reads and strict writes allocate fresh errors in the
function world. The sloppy write follows ordinary global Put and can
add a property to the receiver only if it is extensible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}


open EvalStrictness (reference throwMissing)

def raise : Code State EvalResult.Completion :=
  (functions.lift id (GeneratorMetaComposition.fresh .plain EvalStrictness.errorObject)).bind fun i =>
    .done (.thrown (.object i))

theorem raise_eq (s : State) : effect raise s = some (throwMissing s) := rfl

theorem fresh (hit : Trace raise s c t) :
    t.globals = s.globals ∧ ∃ i, c = .thrown (.object i) ∧
      s.functions.heap.node i = none ∧
      t.functions.heap.node i = some EvalStrictness.errorObject ∧
      ∀ k v, s.functions.heap.node k = some v → t.functions.heap.node k = some v := by
  rw [Trace,trace_iff,raise_eq,Option.some.injEq,throwMissing,Prod.mk.injEq] at hit
  obtain ⟨rfl,rfl⟩ := hit
  obtain ⟨g,i,id,heap⟩ := EvalStrictness.fresh s
  exact ⟨g,i,congrArg EvalResult.Completion.thrown id,heap⟩

def readF : Code State EvalResult.Completion :=
  .read fun s => match s.globals.own (key "f") with
  | none => raise
  | some (.data v ..) => .done (.normal v)
  | _ => .blocked "unsupported accessor"

theorem readF_eq (s : State) : effect readF s = EvalStrictness.readF s := by
  rw [readF,effect,EvalStrictness.readF]
  cases s.globals.own (key "f") with
  | none => rfl
  | some d => cases d <;> rfl

def assign (strict : Bool) : Code State EvalResult.Completion :=
  .read fun s => match s.globals.own (key "unresolvable") with
    | some _ => .blocked "existing global"
    | none => if strict then raise else
      (globals.lift id (EvalObject.put (key "unresolvable") (.primitive .null))).bind fun _ =>
        .done (.normal (.primitive .null))

theorem assign_eq (strict : Bool) (s : State) :
    effect (assign strict) s = EvalStrictness.unresolvable s strict := by
  rw [assign,effect,EvalStrictness.unresolvable]
  cases s.globals.own (key "unresolvable") with
  | some => rfl
  | none =>
    cases strict with
    | true => rfl
    | false =>
      dsimp only
      rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
        resume,lift_store,EvalObject.put_eq]
      dsimp only [globals,projection]
      cases LexicalDynamic.put s.globals (key "unresolvable") (.primitive .null) <;> rfl

theorem missing (absent : s.globals.own (key "unresolvable") = none)
    (extensible : s.globals.extensible = true) :
    Trace (assign true) s (throwMissing s).1 (throwMissing s).2 ∧
      (throwMissing s).2.globals = s.globals ∧
      ∃ t, Trace (assign false) s (.normal (.primitive .null)) t ∧
        t.globals.own (key "unresolvable") = some (.fresh (.primitive .null)) := by
  obtain ⟨reject,g,t,write,created⟩ := EvalStrictness.missing_write absent extensible
  exact ⟨trace_iff.mpr ((assign_eq _ _).trans reject),g,t,
    trace_iff.mpr ((assign_eq _ _).trans write),created⟩

end JsProof.Test262.EvalStrictnessComposition
