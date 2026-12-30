import Test262RegExpCartesianRead

/-! Replay barriers between small groups of steps. The ticket records
the global object, every allocation made by the script, the next row,
and every suspended iterator. Rebuilding from the initial realm also
checks that all other nodes and external state are unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration

structure Ticket where
  global : Objects.Object
  appended : List Objects.Object
  row : Nat
  pending : List Task
  deriving Lean.ToExpr

def pack (s : StateAt) : Ticket :=
  ⟨(s.heap.node globalId).getD {},s.heap.nodes.drop initial.nodes.length,s.row,s.pending⟩

def Ticket.heap (x : Ticket) : World :=
  let h := initial.setNode globalId x.global
  {h with nodes := h.nodes ++ x.appended}

def Ticket.snapshot (x : Ticket) : StateAt := ⟨x.heap,x.row,x.pending⟩
def Ticket.output (x : Ticket) : Option StateAt := some x.snapshot

def chunk (body : Body) : Nat → StateAt → Option StateAt
  | 0,s => some s
  | n+1,s => do chunk body n (← advance body s)

theorem prepend {body : Body} {s t : StateAt} {n k : Nat}
    (part : chunk body k s = some t) (rest : walk body n t = true) :
    walk body (n+k) s = true := by
  induction k generalizing s with
  | zero => cases part;exact rest
  | succ k ih =>
    obtain ⟨u,next,tail⟩ := Assign.bind_some_iff.mp part
    rw [Nat.add_succ,walk]
    split
    · rfl
    · rw [next];exact ih tail

def partialRun (p : Program) (i k : Nat) (x : Ticket) :=
  chunk (action p i) k x.snapshot

def remainder (p : Program) (i n : Nat) (x : Ticket) :=
  walk (action p i) n x.snapshot

theorem combine (p : Program) (i n k : Nat) (x y : Ticket)
    (first : partialRun p i k x = y.output)
    (rest : remainder p i n y = true) : remainder p i (n+k) x = true :=
  prepend first rest

def enter (p : Program) : Option (ObjectId × StateAt) := do
  let (i,h) ← prepare p
  return (i,start p h)

def Ticket.initialized (i : ObjectId) (x : Ticket) : Option (ObjectId × StateAt) :=
  some (i,x.snapshot)

theorem finish (p : Program) (i : Nat) (h : Ticket)
    (init : enter p = h.initialized i) (done : remainder p i limit h = true) :
    check p = true := by
  unfold check
  cases eq : prepare p with
  | none => rw [enter,eq] at init;cases init
  | some pair =>
    obtain ⟨j,t⟩ := pair
    rw [enter,eq] at init
    have e : (j,start p t) = (i,h.snapshot) := Option.some.inj init
    have eqid : j = i := congrArg Prod.fst e
    have state : start p t = h.snapshot := congrArg Prod.snd e
    change walk (action p j) limit (start p t) = true
    rw [eqid,state]
    exact done

end JsProof.Test262.RegExpCartesian
