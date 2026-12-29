import Test262IteratorLocateStage
import Test262TypedRABStableRun

/-!
Direct typed searches and joins. Read the argument expressions even when
an earlier resize should make ValidateTypedArray fail. The binding pass
will reject calls with missing or not-yet-declared arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)

abbrev Tokens := IteratorLocate.Tokens
def lexAll := IteratorLocate.lexAll

structure Piece where
  raw : IteratorLocate.Piece
  raises : Bool := false
  deriving Repr, Lean.ToExpr

structure Query where
  raw : IteratorLocate.Query
  raises : Bool
  deriving Repr, Lean.ToExpr

structure Script where
  setup : Setup
  actions : List (Action Query)
  deriving Repr, Lean.ToExpr

namespace Read

def header : Reader (Name × String) := fun t => do
  let (x,t) ← name t
  let (s,t) ← word (← take [.dot] t)
  return ((x,s),← take [.lp] t)

def search : String → Option Method
  | "includes" => some .includes
  | "indexOf" => some .indexOf
  | "lastIndexOf" => some .lastIndexOf
  | _ => none

def arguments : Reader (Option String × Option Number) := fun t => do
  let (x,t) ← match take [.word "undefined"] t with
    | some t => some (none,t)
    | none => do
      let (x,t) ← IteratorLocate.Read.variableName t
      pure (some x,t)
  if let some t := take [.comma] t then
    let (n,t) ← KeyedTable.Read.number t
    return ((x,some n),← take [.rp] t)
  return ((x,none),← take [.rp] t)

def error : Reader Raw := fun t => do
  let ((x,s),t) ← header t
  let ending := take [.semi,.rc,.rp,.semi]
  if s = "join" then return (⟨x,.join []⟩,← ending (← take [.rp] t))
  let m ← search s
  let ((needle,start),t) ← arguments t
  return (⟨x,.search m needle start .undef⟩,← ending t)

def query : Reader Raw := fun t => do
  if let some t := IteratorResizeCallback.Read.same t then
    let ((x,s),t) ← header t
    if s = "join" then
      let (v,t) ← text (← take [.rp,.comma] t)
      return (⟨x,.join v⟩,← take [.rp,.semi] t)
    let m ← search s
    guard (m = .indexOf ∨ m = .lastIndexOf)
    let ((needle,start),t) ← arguments t
    let (d,t) ← datum (← take [.comma] t)
    return (⟨x,.search m needle start d⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let ((x,"includes"),t) ← header (neg.getD t) | none
  let ((needle,start),t) ← arguments t
  return (⟨x,.search .includes needle start (.flag neg.isNone)⟩,← take [.rp,.semi] t)

def one : Reader Piece := fun t => do
  if let some (s,t) := IteratorStable.Read.setup t then return (⟨.setup s,false⟩,t)
  if let some t := take [.rc] t then return (⟨.close,false⟩,t)
  if let some (m,t) := IteratorStable.Read.mutation t then return (⟨.command (.change m),false⟩,t)
  if let some (f,t) := IteratorLocate.Read.paired t then return (⟨.command f,false⟩,t)
  if let some (d,t) := IteratorLocate.Read.declaration t then return (⟨.command d,false⟩,t)
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .lp,.rp,.arrow,.lc] t then
    let (q,t) ← error t
    return (⟨.command (.observe q),true⟩,t)
  let (q,t) ← query t
  return (⟨.command (.observe q),false⟩,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← one t
    return p::(← parts fuel t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedRABLocate
