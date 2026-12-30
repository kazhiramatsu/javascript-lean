import Test262RegExpUGrammarCuts
import Test262RegExpTemplateCovered

/-! Reconstruct the whole parser and a single continuous heap over
mixed Unicode RegExp observations. Every proposed input section must
have the same effect on all unconsumed token suffixes. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUGrammar
open RegExpTemplateSegments (Segment Words words)
open RegExpRawUnits (Ticket)

def lead : Program → Option Program → Option Program
  | [],rest => rest
  | q::qs,rest => do return q::(← lead qs rest)

theorem lead_tail (qs p : Program) : lead qs (some p) = some (qs ++ p) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [lead,ih];rfl

structure Block where
  input : Segment
  rows : Program
  delta : Ticket
  deriving Lean.ToExpr

structure Valid (before : Ticket) (k : Nat) (b : Block) : Prop where
  read : (fun tail => rows (k+b.rows.length) (b.input.words ++ tail)) =
    (fun tail => lead b.rows (rows k tail))
  step : part before b.rows = (before.extend b.delta).result

def parts (bs : List Block) := bs.map Block.input

def statements : List Block → Program
  | [] => []
  | b::bs => b.rows ++ statements bs

inductive Segments : Nat → Ticket → List Block → Prop where
  | stop : Segments k x []
  | more : Valid x k b → Segments k (x.extend b.delta) bs →
      Segments (k+b.rows.length) x (b::bs)

theorem Segments.parsed (ok : Segments k x bs) :
    rows k (words (parts bs)) = some (statements bs) := by
  induction ok with
  | @stop n _ => cases n <;> rfl
  | @more x k b bs one _ ih =>
    change rows _ (b.input.words ++ words (parts bs)) = _
    rw [congrFun one.read (words (parts bs)),ih,lead_tail]
    rfl

theorem Segments.checked (ok : Segments k x bs) : passed x (statements bs) = true := by
  induction ok with
  | stop => exact end_ok _
  | more part _ ih => exact merge _ _ _ _ part.step ih

end JsProof.Test262.RegExpUGrammar
