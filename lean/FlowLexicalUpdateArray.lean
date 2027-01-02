import FlowLexicalUpdateInc
import FlowSparseArrayLiteral
import FlowAnnexIterationSingle
import Test262LexicalUpdateIterable

/-!
The same source array supplies either a property name through for-in
or an actual value obtained by Get. The cursor state and the receiver
heap remain visible in the intermediate traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open LexicalInit (Site Store Chain)
open LexicalInitComposition (access access_eq reserve install install_eq)
open ForOf.Lexical (Atom num)
open LexicalUpdate (active numeric Computes)
variable {i : Site} {env : Chain} {s t : Store}
open LexicalUpdate (slots array current initialValue iterator noCall Counts totals)
open ForOf.Sparse (realm)


open Objects.ForIn (Cursor Progress)
variable {a b c : Nat} {iterate : Bool} {W : Type}

def enumerate (cursor : Cursor) : Code (Objects.Heap W) Progress :=
  .read fun h =>
    match cursor.base with
    | none => .done .done
    | some id => fetch (h.node id) fun o =>
      .done (Objects.ForIn.choose cursor o (cursor.keys o))

theorem enumerate_eq (cursor : Cursor) (h : Objects.Heap W) :
    effect (enumerate cursor) h = (Objects.ForIn.step h cursor).map fun result => (result,h) := by
  rw [enumerate,effect,Objects.ForIn.step]
  cases cursor.base with
  | none => rfl
  | some id => dsimp only; cases h.node id <;> rfl

theorem enumerate_iff {cursor : Cursor} {h : Objects.Heap W} {progress : Progress} :
    Trace (enumerate cursor) h progress h ↔ Objects.ForIn.Step h cursor progress := by
  rw [Trace,trace_iff,enumerate_eq,← Objects.ForIn.step_iff]
  cases Objects.ForIn.step h cursor with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some result =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def first (iterate : Bool) (a b c : Nat) : Code Store Atom :=
  (SparseArray.literal (some 1) (slots a b c)).bind fun o =>
    if iterate then
      (isolate (realm o) (AnnexIteration.pull .direct o 0)).bind fun
        | (.value v,_) => .done v
        | _ => .blocked "missing array value"
    else
      (isolate (realm o) (enumerate (Objects.ForIn.start 0))).bind fun
        | (.emit key _,_) => .done (.primitive (.text key))
        | _ => .blocked "missing enumerable key"

theorem first_stable (iterate : Bool) (a b c : Nat) (s : Store) :
    Trace (first iterate a b c) s (initialValue iterate a) s := by
  refine bind_iff.mpr ⟨array a b c,s,SparseArray.literal_iff.mpr ⟨LexicalUpdate.literal ..,rfl⟩,?_⟩
  cases iterate with
  | false =>
    exact bind_iff.mpr ⟨(.emit [48] current,realm (array a b c)),s,
      isolate_trace.mpr ⟨enumerate_iff.mpr (LexicalUpdate.first_key ..),rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩
  | true =>
    exact bind_iff.mpr ⟨(.value (num a),realm (array a b c)),s,
      isolate_trace.mpr ⟨AnnexIteration.pull_iff.mpr (LexicalUpdate.first_value ..),rfl⟩,
      done_iff.mpr ⟨rfl,rfl⟩⟩

theorem first_eq (iterate : Bool) (a b c : Nat) (s : Store) :
    effect (first iterate a b c) s = (LexicalUpdate.first iterate a b c).map fun x => (x,s) := by
  rw [trace_iff.mp (first_stable iterate a b c s),LexicalUpdate.first]
  cases iterate with
  | false => rw [ite_eq_right (by decide),(LexicalUpdate.distinct_operands a b c).1];rfl
  | true => rw [ite_eq_left rfl,(LexicalUpdate.distinct_operands a b c).2];rfl

end JsProof.Test262.LexicalUpdateComposition
