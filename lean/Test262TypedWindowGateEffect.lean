import Test262TypedWindowGateRead

/-!
Each assertion gets a private projection of the conversion heap.
Both the precise thrown value and the ordered call list are observable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Event Memory Setup symId firstId secondId ops initial emit raise)

def calls : Cause → Memory
  | .symbol => initial
  | .valueOf => emit initial 6 (.object firstId) []
  | .toString => emit (emit initial 1 (.object secondId) []) 7 (.object secondId) []

def expected (c : Cause) : Outcome (List Event) Span :=
  match c with
  | .symbol => (.typeError,initial)
  | _ => (.throwValue (.object initial.nodes.length),(raise (calls c)).2)

variable {w : Witness} {m : Method} {stop : Bool} {c : Cause}

theorem failure (zero : w.length = some 0) (m : Method) (stop : Bool) (c : Cause) :
    TypedArrays.Window.Prepared (ops c.setup) w (request m stop c) initial (expected c) := by
  rw [← TypedArrays.Window.prepared_iff,TypedArrays.Window.prepare,
    TypedArrays.Window.ordinary_length _ zero]
  cases stop <;> cases c <;> rfl

theorem no_window (effect :
    TypedArrays.Window.Prepared (ops c.setup) w (request m stop c) initial (expected c))
    (cut : Span) (h : Memory) :
    ¬ TypedArrays.Window.Prepared (ops c.setup) w (request m stop c) initial (.normal cut,h) := by
  intro other
  have eq := (TypedArrays.Window.prepared_iff.mpr effect).symm.trans
    (TypedArrays.Window.prepared_iff.mpr other)
  cases c <;> cases eq

theorem ordered (c : Cause) :
    (expected c).2.extra.reverse =
      match c with
      | .symbol => []
      | .valueOf => [(6,.object firstId,[])]
      | .toString => [(1,.object secondId,[]),(7,.object secondId,[])] := by
  cases c <;> rfl

theorem fresh_error (c : Cause) (object : c ≠ .symbol) :
    (expected c).1 = .throwValue (.object initial.nodes.length) ∧
      (expected c).2.nodes = initial.nodes ++ [{prototype:=some 8}] := by
  cases c with
  | symbol => exact False.elim (object rfl)
  | _ => exact ⟨rfl,rfl⟩
end JsProof.Test262.TypedWindowGate
