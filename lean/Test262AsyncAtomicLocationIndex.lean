import Test262AsyncAtomicPair

/-!
Rebuild the supplied five-element shared view. Check the two waiting locations, two gaps and the counter using the actual element width. Queue keys are byte offsets within this single isolated SharedArrayBuffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

def layout (v : View) : Layout := ⟨v.layout.big,true,5⟩

def width (v : View) := v.format.width

def offset (v : View) (i : Nat) := i * width v

def location (v : View) (i : Nat) : AtomicAccess.Location :=
  ⟨(layout v).fixed.record,i,offset v i⟩

def position : Agent → Nat
  | .a => 0
  | .b => 2

def point (v : View) (x : Agent) := offset v (position x)

def data (v : View) (little : Bool) (x : Agent) :=
  (layout v).fixed.span little (position x)

def count (v : View) (little : Bool) :=
  (layout v).fixed.span little 4

theorem view (v : View) (little : Bool) :
    (layout v).fixed.size = 5 * width v ∧ width v > 0 ∧
    (layout v).fixed.record.length = some 5 ∧
    (count v little).width = v.format.width ∧ fmt (layout v) = v.format ∧
    (count v little).start = offset v 4 := by
  cases v <;> exact ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩

theorem cell (v : View) (little : Bool) (x : Agent) :
    (data v little x).width = width v ∧
    (data v little x).start = point v x ∧
    (data v little x).buffer = (count v little).buffer ∧
    (count v little).Apart (data v little x) ∧
    (data v little x).Apart (data v little x.other) := by
  cases little <;> cases v <;> cases x <;> refine ⟨rfl,rfl,rfl,.inr (.inr (by decide)),?_⟩
  all_goals first | exact .inr (.inl (by decide)) | exact .inr (.inr (by decide))

theorem separate (v : View) :
    point v .a ≠ point v .b ∧
    offset v 1 ≠ point v .a ∧ offset v 1 ≠ point v .b ∧
    offset v 3 ≠ point v .a ∧ offset v 3 ≠ point v .b := by
  cases v <;> decide

def request (i : Nat) := AtomicViews.indexOf (.ofNat i)

theorem count_access (v : View) :
    AtomicAccess.access .add (layout v).target (request 4) () = (.ok (location v 4),()) ∧
    AtomicAccess.access .load (layout v).target (request 4) () = (.ok (location v 4),()) := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem word_access (v : View) (x : Agent) :
    AtomicAccess.access .waitAsync (layout v).target (request (position x)) () =
      (.ok (location v (position x)),()) ∧
    AtomicAccess.access .notify (layout v).target (request (position x)) () =
      (.ok (location v (position x)),()) ∧
    (location v (position x)).offset = point v x := by
  cases v <;> cases x <;> exact ⟨rfl,rfl,rfl⟩

theorem gap_access (v : View) :
    AtomicAccess.access .notify (layout v).target (request 1) () = (.ok (location v 1),()) ∧
    AtomicAccess.access .notify (layout v).target (request 3) () = (.ok (location v 3),()) := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem timeout : AtomicImmediate.clamp .posInfinity = .infinity := rfl

end JsProof.Test262.AsyncAtomicLocation
