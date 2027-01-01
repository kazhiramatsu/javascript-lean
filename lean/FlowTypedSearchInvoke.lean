import FlowTypedSearchSnapshot
import FlowLinearIsolate

/-!
Validate the receiver and capture its length before evaluating
fromIndex. Empty receivers return without invoking any conversion.
After conversion, resolve numeric keys against the new backing. The
needle is passed to the comparison untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}


open ArraySearch (answer window)
open TypedArrays.Search (result)
abbrev Answer := Objects.Completion Objects.Value
abbrev OffsetPlan (S : Type) := Code S (Objects.Completion (Option Offset))

def traverse (d : Backing S A) (p : Input S) (n : Nat) (off : Option Offset) : Code S Answer :=
  .read fun t =>
    let q := d.query p t (window p.method n off)
    (isolate (d.heap t) (scan q)).bind fun receipt =>
      .done (receipt.1.result.map (answer p.method))

def invoke (d : Backing S A) (p : Input S) (index : OffsetPlan S) : Code S Answer :=
  .read fun s =>
    match p.length s with
    | none => .done .typeError
    | some 0 => .done (.normal (answer p.method none))
    | some (n+1) => index.bind fun status =>
      match status with
      | .typeError => .done .typeError
      | .throwValue e => .done (.throwValue e)
      | .normal off => traverse d p (n+1) off

theorem traverse_eq {n : Nat} {off : Option Offset}
    (ok : Probes (d.query p s (window p.method n off)) (d.heap s) (p.read s)) :
    effect (traverse d p n off) s = some (.normal (answer p.method
      (result p.method p.needle (p.read s) (window p.method n off))),s) := by
  obtain ⟨log,events,done⟩ := scanned ok
  rw [traverse,effect]
  dsimp only
  rw [Flow.Linear.sequence,isolate_eq,events]
  dsimp only [Option.map,Bind.bind,Option.bind,effect]
  rw [done]
  rfl

variable {index : OffsetPlan S} {ans : Answer}

theorem empty (zero : p.length s = some 0) (index : OffsetPlan S) :
    Trace (invoke d p index) s (.normal (answer p.method none)) s := by
  rw [Trace,trace_iff,invoke,effect,zero]
  rfl

theorem invoke_eq (conversion : effect index s = some (p.convert s)) (ok : Snapshots d p s) :
    effect (invoke d p index) s = some (TypedArrays.Search.run p s) := by
  rw [invoke,effect,TypedArrays.Search.run]
  cases len : p.length s with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only
      rw [Flow.Linear.sequence,conversion]
      cases done : p.convert s with
      | mk c t =>
        cases c with
        | typeError | throwValue => rfl
        | normal off => exact traverse_eq (ok n off t len done)

theorem invoke_iff (conversion : effect index s = some (p.convert s)) :
    Snapshots d p s ∧ Trace (invoke d p index) s ans u ↔ Invoked d p s (ans,u) := by
  constructor
  · rintro ⟨snap,ran⟩
    rw [Trace,trace_iff,invoke_eq conversion snap,Option.some.injEq] at ran
    exact (TypedArrays.Search.run_iff (snapshots_iff.mp snap)).mp ran
  · intro ran
    have ok := snapshots ran
    refine ⟨ok,?_⟩
    rw [Trace,trace_iff,invoke_eq conversion ok,ran.runs]

end JsProof.Test262.TypedSearchComposition
