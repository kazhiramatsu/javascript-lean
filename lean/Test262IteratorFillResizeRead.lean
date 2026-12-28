import Test262IteratorResizeEditCompare
import Test262IteratorResizeSliceSyntax
import Test262TypedArrayWriteSet

/-!
Read the helper and each fixed-view fill in full. The valueOf object
occupies exactly one argument slot. Its result is an exactly representable
nonnegative integer, and the wrapper executes a single-cell range.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFillResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open TypedArrayWrite (Layout)
open IteratorResizeEdit (fixed gather gathered Gathered)


abbrev Tokens := Lex.Tokens
def lexAll := IteratorResizeEdit.lexAll

inductive Slot where
  | value | first | stop
  deriving Repr, Lean.ToExpr, DecidableEq

structure Case where
  original : Nat
  reduced : Nat
  slot : Slot
  value : Nat
  first : Nat
  stop : Nat
  want : List Datum
  deriving Repr, Lean.ToExpr

def Case.operand (c : Case) : Nat :=
  match c.slot with
  | .value => c.value
  | .first => c.first
  | .stop => c.stop

def Case.edit (c : Case) : Edit := ⟨c.reduced,.ofNat c.operand⟩

namespace Read

def arg : Reader (Option Nat) := fun t => do
  if let some t := take [.word "evil"] t then return (none,t)
  let (n,t) ← nat t
  return (some n,t)

def loop : Reader Case := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let ((.fixed,true),t) ← IteratorSearch.Read.array n t | none
  let (edit,t) ← IteratorResizeSlice.Read.change t
  let result ← Arrays.asLength edit.value
  guard (edit.value = .ofNat result)
  let (x,t) ← arg (← take [.word "ArrayFillHelper",.lp,.word "fixedLength",.comma] t)
  let (a,t) ← arg (← take [.comma] t)
  let (b,t) ← arg (← take [.comma] t)
  let slot ← match x,a,b with
    | none,some _,some _ => some Slot.value
    | some _,none,some _ => some Slot.first
    | some _,some _,none => some Slot.stop
    | _,_,_ => none
  let t ← compare (← take [.rp,.semi] t)
  let (.reader,t) ← IteratorResizeEdit.Read.observation t | none
  let (xs,t) ← items 9 (← take [.comma,.lb] t)
  return (⟨n,edit.size,slot,x.getD result,a.getD result,b.getD result,xs⟩,
    ← take [.rp,.semi,.rc] t)

def loops : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← loop t
    return c :: (← loops n t)

end Read

def parse (t : Tokens) : Option (List Case) := do
  Read.loops 8 (← take IteratorResizeEdit.Read.helpers t)

inductive Piece where
  | helpers
  | loop (c : Case)
  deriving Repr, Lean.ToExpr

def read (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  if let some [] := take IteratorResizeEdit.Read.helpers t then return .helpers
  let (c,[]) ← Read.loop t | none
  return .loop c

def Case.check (c : Case) :=
  decide (c.original ≤ 8 ∧ c.reduced < c.original ∧ c.stop = c.first+1 ∧
    c.stop ≤ c.original ∧ c.value < 21) &&
    gather ((IteratorStable.empty c.original).after c.reduced) c.want
end JsProof.Test262.IteratorFillResize
