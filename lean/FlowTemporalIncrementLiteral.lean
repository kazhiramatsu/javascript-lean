import FlowTemporalIncrementEvents

/-!
Evaluate the increment only after any prior small-unit definition
or spread. CreateDataProperty uses the value returned by expression
evaluation. Its number and newly allocated options object are shared
with the following method and field-read operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


def evaluate (e : TemporalIncrement.Expr) : Code S Number :=
  match e.eval with
  | none => .blocked "invalid increment expression"
  | some n => .done n

theorem evaluate_iff : Runs sys (evaluate e) w x t ↔ ValueOf e x ∧ w = t := by
  rw [evaluate,← eval_iff]
  cases e.eval with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some n => rw [Runs.done_iff,Option.some.injEq]

def literal (r : Realm) (l : Layout) (i : ObjectId) (e : TemporalIncrement.Expr) :
    Code S Number :=
  (fresh r).bind fun j =>
    seq (fill i j l) <|
    (evaluate e).bind fun x =>
      seq (define j .roundingIncrement (.primitive (.number x))) (.done x)

theorem literal_run (pre : Table r w l i d) (given : Literal r l i d e x w t) :
    Runs sys (literal r l i e) w x t := by
  obtain ⟨u,start,number,put⟩ := given.evaluated
  exact Runs.bind_iff.mpr ⟨_,_,fresh_iff.mpr ⟨given.fresh,rfl,rfl⟩,seq_iff.mpr
    ⟨u,(fill_iff pre).mpr start,Runs.bind_iff.mpr ⟨x,u,evaluate_iff.mpr ⟨number,rfl⟩,
      seq_iff.mpr ⟨t,define_iff.mpr put,.done⟩⟩⟩⟩

theorem literal_value (ran : Runs sys (literal r l i e) w x t) : ValueOf e x := by
  obtain ⟨_,_,_,after⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,next⟩ := seq_iff.mp after
  obtain ⟨_,_,eval,last⟩ := Runs.bind_iff.mp next
  obtain ⟨_,_,done⟩ := seq_iff.mp last
  cases done
  exact (evaluate_iff.mp eval).1

theorem literal_effect (pre : Table r w l i d) (ran : Runs sys (literal r l i e) w x t) :
    Literal r l i d e x w t ∧ w.extendsHeap t := by
  obtain ⟨u,made,ext⟩ := TemporalIncrement.literal pre (literal_value ran)
  obtain ⟨_,rfl⟩ := deterministic ran (literal_run pre made)
  exact ⟨made,ext⟩

theorem literal_iff (pre : Table r w l i d) :
    Runs sys (literal r l i e) w x t ↔ Literal r l i d e x w t :=
  ⟨fun ran => (literal_effect pre ran).1,literal_run pre⟩

theorem literal_frame (pre : Table r w l i d) (given : Literal r l i d e x w t) :
    w.extendsHeap t :=
  (literal_effect pre (literal_run (sys:=TemporalWorld.system) pre given)).2

end JsProof.Test262.TemporalIncrementComposition
