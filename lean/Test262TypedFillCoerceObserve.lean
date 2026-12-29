import Test262TypedFillCoerceCast
import Test262TypedRangeFillObserve

/-!
Check every successful fill through the byte-store history and indexed
fetch relation. On failure the conversion heap may change but no fill
plan exists, so the same single-cell receiver can be re-used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFillCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedSetOffset (Arg Trace argument)
open TypedSetGate (isBig)
open TypedArrays.Ranges (Request Plan Ops Runs prepare)
open TypedSetStore (Concrete admitted image)
open TypedRangeFill (edits Answer)
open TypedStaticStore (record layout)

def matchesClaim (k : Family) (init : Datum) : Claim → Result → Bool
  | .wrongType,.wrongType | .invalidSyntax,.invalidSyntax => true
  | .same d,.normal x =>
    decide (image [init] (edits x 0 1) = [d]) && admitted k [init] (edits x 0 1)
  | _,_ => false

def Call.check (c : Call) (k : Family) (init : Datum) : Bool :=
  (cast k c.value.primitive).any (matchesClaim k init c.claim)

def Observation (w : Witness) (init : Datum) : Claim → Result → Prop
  | .wrongType,.wrongType | .invalidSyntax,.invalidSyntax => True
  | .same d,.normal x => Answer w [init] [d] x 0 1
  | _,_ => False

def Executes (k : Family) (e : Element) (f : Factory) (init : Datum) (c : Call) : Prop :=
  let w := record 1 e f
  let x := c.value
  TypedRange.Lookup "fill" TypedRange.filler (layout 1 e f) w.capacity ∧
  ∃ r, cast k x.primitive = some r ∧
    Runs (machine k x w.length) (x.heap {}) (request x) (outcome (x.heap {} x.calls) r) ∧
    Observation w init c.claim r

variable {k : Family} {e : Element} {f : Factory} {flags : Features} {half : Bool}
  {init : Datum} {c : Call}

theorem observed {claim : Claim} {r : Result} (ok : matchesClaim k init claim r = true)
    (seen : e ∈ k.elements half) (choice : f ∈ factories .mutable flags) :
    Observation (record 1 e f) init claim r := by
  cases claim <;> cases r <;> try trivial
  all_goals try solve | cases ok
  case same.normal d x =>
    rw [matchesClaim,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := TypedSetStore.concrete ok.2 seen choice
    refine ⟨TypedRangeFill.written _ _ _,fun le => ?_⟩
    obtain ⟨log,ran⟩ := ready.replay le
    exact ⟨log,ran,TypedRangeFill.applied ran ok.1⟩

theorem executes (ready : Concrete [init] [] e f) (ok : c.check k init = true)
    (seen : e ∈ k.elements half) (choice : f ∈ factories .mutable flags) :
    Executes k e f init c := by
  rw [Call.check] at ok
  cases hit : cast k c.value.primitive with
  | none => rw [hit] at ok;cases ok
  | some r =>
    rw [hit] at ok
    have size : (record 1 e f).length = some 1 := ready.length
    refine ⟨TypedRange.fill_lookup _ _,r,hit,?_,observed ok seen choice⟩
    rw [size]
    exact opened hit
end JsProof.Test262.TypedFillCoerce
