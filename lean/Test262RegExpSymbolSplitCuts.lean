import Test262RegExpSymbolSplitRun

/-! Keep the global node and all fresh allocations between statements.
The kernel checks equality of the entire result heap at each boundary.
An attempted change to any retained intrinsic would invalidate the cut. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpSymbolSplit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open RegExpSymbolCall (Header binding prepare Prepared prepared encodePath)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Literal)
open RegExpTemplate (text)
open RegExpIterator (globalId)

structure Ticket where
  global : Objects.Object
  appended : List Objects.Object
  deriving Lean.ToExpr

def pack (h : World) : Ticket :=
  ⟨(h.node globalId).getD {},h.nodes.drop RegExpSymbolCall.initial.nodes.length⟩

def Ticket.snapshot (x : Ticket) : World :=
  let h := RegExpSymbolCall.initial.setNode globalId x.global
  {h with nodes := h.nodes ++ x.appended}

def Ticket.output (x : Ticket) : Option World := some x.snapshot

def Ticket.pair (j : ObjectId) (t : Ticket) : Option (ObjectId × World) := some (j,t.snapshot)

theorem combineStep (b : Header) (x : Row) (h u t : Ticket) (j : ObjectId)
    (call : produce b h.snapshot x = u.pair j)
    (output : emit j u.snapshot x.expected = t.output) : step b h.snapshot x = t.output := by
  rw [step,call]
  exact output

def remainder (b : Header) (h : Ticket) (xs : List Row) :=
  (execute b h.snapshot xs).isSome

theorem continueRows (b : Header) (h t : Ticket) (x : Row) (xs : List Row)
    (head : step b h.snapshot x = t.output)
    (tail : remainder b t xs = true) : remainder b h (x::xs) = true := by
  rw [remainder,execute,head]
  exact tail

def valid (p : Program) := decide (p.header.kind = .split) && !p.rows.isEmpty

theorem finish (p : Program) (h : Ticket) (shape : valid p = true)
    (start : prepare p.header = h.output)
    (done : remainder p.header h p.rows = true) : check p = true := by
  change (valid p && (run p).isSome) = true
  rw [shape,run,start]
  exact done

end JsProof.Test262.RegExpSymbolSplit
