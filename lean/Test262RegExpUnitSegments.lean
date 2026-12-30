import Test262RegExpTemplateCovered
import Test262RegExpUnitEscapeCuts

/-! A row block must put back its entire unknown token suffix.
This is an equality of functions proved by kernel reduction. It is
strictly stronger than testing the block with an empty suffix. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUnitEscape
open RegExpTemplateSegments (Segment Words All Seen projected words sources)
open RegExpRawUnits (Row Ticket root)
open RegExpNameParts (Spells)
open RegExpDynamicChecks (checks)
open Objects.RegExpBadFixed (rejects)
open Values (Text)

def lead : List Row → Option Program → Option Program
  | [],rest => rest
  | q::qs,rest => do
    let tail ← lead qs rest
    return ⟨q::tail.valid,tail.errors⟩

def appendRows (qs : List Row) (p : Program) : Program := ⟨qs ++ p.valid,p.errors⟩

theorem lead_tail (qs : List Row) (p : Program) :
    lead qs (some p) = some (appendRows qs p) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [lead,ih];rfl

structure Block where
  input : Segment
  rows : List Row
  delta : Ticket
  deriving Lean.ToExpr

structure Valid (before : Ticket) (k : Nat) (b : Block) : Prop where
  read : (fun tail => rows (k+b.rows.length) (b.input.words ++ tail)) =
    (fun tail => lead b.rows (rows k tail))
  step : RegExpRawUnits.part before b.rows = (before.extend b.delta).result

def parts (bs : List Block) (tail : List Segment) := bs.map Block.input ++ tail

def statements : List Block → List Row
  | [] => []
  | b::bs => b.rows ++ statements bs

inductive Segments (tail : List Segment) (errors : List Text) :
    Nat → Ticket → List Block → Prop where
  | stop : rows k (words tail) = some ⟨[],errors⟩ → Segments tail errors k x []
  | more : Valid x k b → Segments tail errors k (x.extend b.delta) bs →
      Segments tail errors (k+b.rows.length) x (b::bs)

theorem Segments.parsed (ok : Segments ss es k x bs) :
    rows k (words (parts bs ss)) = some ⟨statements bs,es⟩ := by
  induction ok with
  | stop last => exact last
  | @more x k b bs one _ ih =>
    change rows _ (b.input.words ++ words (parts bs ss)) = _
    rw [congrFun one.read (words (parts bs ss)),ih,lead_tail]
    rfl

theorem Segments.checked (ok : Segments ss es k x bs) : passed x (statements bs) = true := by
  induction ok with
  | stop => exact end_ok _
  | more part _ ih => exact merge _ _ _ _ part.step ih

end JsProof.Test262.RegExpUnitEscape
