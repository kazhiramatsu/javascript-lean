import FlowClassicForLetBlocks
import Test262ClassicForLet

/-!
A line terminator can place an assignment after an empty loop. The
false test excludes even a blocked or effectful body. Any fresh global
comes from the following statement and the new property is configurable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer globals)
open ClassicForLet (Head Block next endOf)
open ClassicForDeep (Cell)
open ClassicForDeepComposition (put put_iff)
variable {s t : Scalar} {e : Head} {b : Block} {bs cs : List Block}


open ClassicForLet (EmptyHead Follows)
variable {trailing : Option Scalar} {form : EmptyHead}

def cold (body : Code Cell Exit) : Actions Cell where
  init := .done (.ok ())
  copy := .done (.ok ())
  test := .done (.ok (.primitive (.flag false)))
  body := body
  increment := .done (.ok ())

def empty (form : EmptyHead) (body : Code Cell Exit) : Actions Cell :=
  match form with
  | .counted => cold body
  | .whileLoop => cold body

theorem cold_model (form : EmptyHead) (body : Cell → Exit × Cell) :
    Models (empty form (ClassicForComposition.perform body)) (form.machine body) := by
  cases form <;> exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,
    ClassicForComposition.perform_eq _,fun _ => rfl⟩

theorem skipped (form : EmptyHead) (body : Code Cell Exit) (s : Cell) :
    Execution (empty form body) [] 1 s ⟨.test,.normal (some .undef),s⟩ := by
  rw [← ClassicForComposition.heads_iff,trace_iff]
  cases form <;> rfl

def afterLoop (form : EmptyHead) (body : Code Cell Exit) (trailing : Option Scalar) :
    Code Cell Scalar :=
  (finishAt (empty form body) [] 1).bind fun _ =>
    match trailing with
    | none => .done .undef
    | some v => (put false v).bind fun _ => .done v

def Cold (form : EmptyHead) (trailing : Option Scalar) : Prop :=
  ∀ body, Trace (afterLoop form body trailing) .missing
    (ClassicForLet.after trailing).1 (ClassicForLet.after trailing).2

theorem follows_iff : Cold form trailing ↔ Follows trailing := by
  constructor
  · intro all
    have trace := all (.blocked "unreachable")
    cases trailing with
    | none => rfl
    | some v =>
      rw [Trace,trace_iff,afterLoop.eq_def,sequence,trace_iff.mp
        (finish_iff.mpr (skipped form _ .missing))] at trace
      have step : Trace ((put false v).bind fun _ => .done v) .missing v (.own true v) :=
        trace_iff.mpr trace
      obtain ⟨_,first,last⟩ := AnnexEvalComposition.then_iff.mp step
      obtain ⟨_,rfl⟩ := done_iff.mp last
      exact ⟨put_iff.mp first,rfl⟩
  · intro pinned body
    rw [Trace,trace_iff,afterLoop.eq_def,sequence,trace_iff.mp
      (finish_iff.mpr (skipped form _ .missing))]
    cases trailing with
    | none => rfl
    | some v =>
      have assigned : Trace (put false v) .missing () (ClassicForLet.after (some v)).2 :=
        put_iff.mpr pinned.1
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,trace_iff.mp assigned]
      rfl

end JsProof.Test262.ClassicForLetComposition
