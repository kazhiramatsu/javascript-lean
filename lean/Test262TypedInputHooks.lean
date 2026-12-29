import Test262TypedInputHooksEffects

/-!
Factory dispatch separates errors inside makeArrayBuffer from a
failure in the user's outer new TA expression. Later buffer operations
and the outer construction cannot run after a helper exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedStaticGate.Id (arrayProto valueOf method list)
open Iteration.Indexed (Cursor)
open ArraySearch (limit)

def verify (p : Program) :=
  decide (p.family ≠ .all ∧ p.earlier < 10) &&
    (check p .array && check p .like && check p .iterable)

inductive Attempt (p : Program) (e : Element) : Factory → Stage → Prop where
  | caller : route f = (s,.caller) → Script p s e h out →
      Attempt p e f .caller
  | helper : route f = (.array,.helper) → Script p .array e h out →
      Attempt p e f .helper

theorem buffer_failed_inside {p : Program} {e : Element} {f : Factory} {stage : Stage}
    (buffer : route f = (.array,.helper)) (ran : Attempt p e f stage) :
    stage = .helper ∧ ∃ h out, Script p .array e h out ∧ out.phase = .put ∧
      out.heap.extra.raw = [p.first] := by
  cases ran with
  | caller tag _ => rw [buffer] at tag;cases tag
  | helper _ checked => exact ⟨rfl,_,_,checked,checked.trace.1,checked.trace.2.2.2.1⟩

inductive Helpers (p : Program) (half : Bool) : List Factory → Prop where
  | nil : Helpers p half []
  | cons : Visits (fun e => Attempt p e f (route f).2) (p.family.elements half) →
      Helpers p half fs → Helpers p half (f::fs)

def Passed (p : Program) := ∀ (flags : Features) half, Helpers p half flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨ready,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨family,small⟩ := of_decide_eq_true ready
  have all : ∀ s, check p s = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨dense,like⟩ := Bool.and_eq_true_iff.mp a
    intro s
    cases s
    · exact dense
    · exact like
    · exact b
  intro flags half
  induction flags.factories with
  | nil => exact .nil
  | cons f fs ih =>
    refine .cons (TypedArrayFamily.visits_iff.mpr ?_) ih
    intro e hit
    obtain ⟨h,out,ran⟩ := checked small (member family hit) (all (route f).1)
    cases f <;> first | exact .caller rfl ran | exact .helper rfl ran

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInputHooks
