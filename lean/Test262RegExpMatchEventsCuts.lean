import Test262RegExpMatchEventsRead

/-! Kernel checkpoints. The full table is reconstructed from the
immutable intrinsic prefix, the current global and every new node.
The equalities use canonical states, including every affected property.
Failure controls must reach the final observation to use this split. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents.Cuts
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

structure Ticket where
  global : Objects.Object
  appended : List Objects.Object
  deriving Lean.ToExpr

def pack (h : World) : Ticket :=
  ⟨(h.node globalId).getD {},h.nodes.drop initial.nodes.length⟩

def Ticket.snapshot (x : Ticket) : World :=
  let h := initial.setNode globalId x.global
  {h with nodes := h.nodes ++ x.appended}

def output (x : Option Ticket) := x.map Ticket.snapshot
def active (s : Site) (t : Ticket) := some (s,t.snapshot)
def prepared (x : Start) (t : Ticket) := some (x,t.snapshot)
def answer (v : Objects.Value) (t : Ticket) : Option (Outcome State Objects.Value) :=
  some (.normal v,t.snapshot)

def advance (p : Header) (s : Site) (x : Start) (i : ObjectId) :=
  RegExpMatchLens.step (response p s) (executor p s)
    (RegExpMatches.request s.receiver x.subject x.flags) i

def one (p : Header) (s : Site) (x : Start) (i n : Nat) (u : Ticket) :=
  advance p s x i ⟨u.snapshot,n⟩

def more (n : Nat) (t : Ticket) : Option (RegExpMatches.Action × RegExpMatches.Cursor State) :=
  some (.again,⟨t.snapshot,n+1⟩)

def quit (n : Nat) (v : Objects.Value) (t : Ticket) :
    Option (RegExpMatches.Action × RegExpMatches.Cursor State) :=
  some (.exit (.normal v),⟨t.snapshot,n⟩)

def rest (p : Header) (s : Site) (x : Start) (i n : Nat) (u : Ticket) :
    Option (Outcome State Objects.Value) := do
  let (c,y) ← PostTest.run (advance p s x i) (budget-n) ⟨u.snapshot,n⟩
  return (c,y.heap)

def Fuel (n : Nat) := budget-n = budget-(n+1)+1

theorem stop (p : Header) (s : Site) (x : Start) (i n : Nat) (u : Ticket)
    (v : Objects.Value) (t : Ticket) (fuel : Fuel n) (last : one p s x i n u = quit n v t) :
    rest p s x i n u = answer v t := by
  unfold Fuel at fuel
  unfold one quit at last
  rw [rest,fuel,PostTest.run,last]
  rfl

theorem continueLoop (p : Header) (s : Site) (x : Start) (i n : Nat) (u w : Ticket)
    (v : Objects.Value) (t : Ticket) (fuel : Fuel n)
    (hit : one p s x i n u = more n w) (tail : rest p s x i (n+1) w = answer v t) :
    rest p s x i n u = answer v t := by
  unfold Fuel at fuel
  unfold one more at hit
  rw [rest,fuel,PostTest.run,hit]
  exact tail

theorem many (p : Header) (s : Site) (x : Start) (i : Nat) (u : Ticket)
    (v : Objects.Value) (t : Ticket) (array : x.array = some i)
    (steps : rest p s x i 0 u = answer v t) :
    resume p s x u.snapshot = answer v t := by
  rw [resume,array]
  exact steps

theorem combine (p : Header) (row : Row) (h : Ticket) (s : Site) (t : Ticket) (x : Start)
    (u : Ticket) (v : Objects.Value) (w : Ticket) (z : Option Ticket)
    (a : prepare p row.inputs h.snapshot = active s t)
    (b : openMatch p s t.snapshot = prepared x u)
    (c : resume p s x u.snapshot = answer v w)
    (d : finish p s x row.observe v w.snapshot = output z) :
    step p h.snapshot row = output z := by
  rw [step,a]
  change Option.bind (openMatch p s t.snapshot) _ = _
  rw [b]
  change Option.bind (resume p s x u.snapshot) _ = _
  rw [c]
  exact d

def pending (p : Header) (t : Option Ticket) (xs : List Row) :=
  ((output t).bind fun h => execute p h xs).isSome

theorem continueRows (p : Header) (row : Row) (u : Ticket) (t : Option Ticket)
    (xs : List Row) (verdict : Bool)
    (head : step p u.snapshot row = output t)
    (tail : pending p t xs = verdict) : pending p (some u) (row::xs) = verdict := by
  change (execute p u.snapshot (row::xs)).isSome = verdict
  rw [execute,head]
  exact tail

theorem conclude (p : Program) (h : Ticket) (verdict : Bool)
    (start : setup p.header = output (some h))
    (done : pending p.header (some h) p.rows = verdict) : check p = verdict := by
  rw [check,run,start]
  exact done

end JsProof.Test262.RegExpMatchEvents.Cuts
