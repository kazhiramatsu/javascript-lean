import Test262KeyedValidNaN
import Test262TypedSetCopyPayload

/-!
A value-level calculation for the nine expressions in nans.js already
exists in KeyedValid.NanInputs. Keep their origins distinct. The
history abstraction admits a separate NaN representation in each
lane and quantifies over all allowed payloads at readback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)

def count := 9
def nan : Datum := .number .nan
def column (n : Nat) : Column := List.replicate n nan

def Inputs :=
  KeyedValid.NanInputs.inputs = some (List.replicate count .nan) ∧
  (List.range count).all KeyedValid.NanInputs.arithmetic = true ∧
  column count = (List.replicate count Number.nan).map Datum.number

theorem inputs : Inputs :=
  ⟨KeyedValid.NanInputs.inputs_nan,KeyedValid.NanInputs.all_indices,rfl⟩

def Float (e : Element) := e = .float64 ∨ e = .float32 ∨ e = .float16

variable {e : Element} {half le : Bool} {n i : Nat}

theorem floating (seen : e ∈ floats half) : Float e := by
  cases half
  · change e ∈ [Element.float64,.float32] at seen
    rw [List.mem_cons,List.mem_singleton] at seen
    exact seen.imp_right Or.inl
  · change e ∈ [Element.float64,.float32,.float16] at seen
    rw [List.mem_cons,List.mem_cons,List.mem_singleton] at seen
    exact seen

theorem Float.lane (is : Float e) : TypedColumn.Converts e nan nan := by
  apply TypedColumn.lane_iff.mp
  rcases is with rfl | rfl | rfl <;> kernel_rfl

theorem Float.normalized (is : Float e) (n : Nat) :
    Normalized e (column n) (column n) := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .cons is.lane ih

theorem nan_at (hit : i < n) : atIndex (column n) i = some nan := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ hit)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hit)

def stock (e : Element) := TypedColumn.witness false (column count) e .passthrough

theorem batch (is : Float e) (little : Bool) :
    ∃ log, Built false (column count) (column count) e .passthrough little log ∧
      (∃ pick, Admits pick log) ∧ ∀ pick : Encoding, Admits pick log →
      ∀ j, j < count → (Snapshot.mk (stock e) little (replay pick log)).value j =
        .primitive nan := by
  have legal : TypedColumn.ready false (column count) e = true := rfl
  obtain ⟨log,done⟩ := TypedColumn.built (flags:=⟨false,false,false⟩) (f:=.passthrough)
    legal (TypedColumn.normalize_iff.mpr (is.normalized count)) (fun _ => rfl) (.head _) little
  exact ⟨log,done,⟨_,done.admits⟩,fun _ allowed _ hit => done.read allowed (nan_at hit)⟩

inductive Cases (checks : Element → Factory → Prop) (half : Bool) : List Factory → Prop where
  | done : Cases checks half []
  | next : Visits (fun e => checks e f) (floats half) →
      Cases checks half fs → Cases checks half (f::fs)

theorem visits {checks : Element → Factory → Prop} {fs : List Factory} (half : Bool)
    (one : ∀ f ∈ fs, ∀ e, Float e → checks e f) : Cases checks half fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih =>
    refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g mem => one g (.tail _ mem))
    exact fun e seen => one _ (.head _) _ (floating seen)
end JsProof.Test262.TypedNaNCopy
