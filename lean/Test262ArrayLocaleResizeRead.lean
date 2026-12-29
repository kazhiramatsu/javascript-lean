import Test262TypedLocaleResizeRead

/-!
Keep borrowed calls and ordinary helper calls distinct. The stock
helper uses Array.prototype.join and the side-effect version uses +=.
The direct typed-array method and TypeError expectations are excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)

abbrev Tokens := Lex.Tokens
abbrev Script := TypedLocaleResize.Script
def lexAll := TypedLocaleResize.lexAll

inductive Piece where
  | stock
  | part (p : TypedLocaleResize.Piece)
  deriving Repr, Lean.ToExpr

namespace Read

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "listToString",.lp,.word "list",.rp,.lc,
    .word "const",.word "comma",.eq,.lb,.str [],.comma,.str [],.rb] t
  let t ← take [.semi,.word "return"] (← take TypedLocaleResize.Read.called t)
  let ⟨.word "list",_,false⟩::t := t | none
  take [.dot,.word "join",.lp,.word "comma",.rp,.semi,.rc] t

def check : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Array",.dot,
    .word "prototype",.dot,.word "toLocaleString",.dot,.word "call",.lp] t
  let (x,t) ← name t
  let t ← take [.rp,.comma,.word "listToString",.lp,.lb] t
  let (xs,t) ← TypedLocaleResize.Read.list 9 t
  return (.invoke x (some xs),← take [.rp,.rp,.semi] t)

def one : Reader Piece := fun t => do
  if let some (a,t) := check t then return (.part (.step a),t)
  if let some t := helper t then return (.stock,t)
  let (p,t) ← TypedLocaleResize.Read.one t
  if let .step (.invoke ..) := p then none
  return (.part p,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← parts n t)

def unwrap : List Piece → Option (List TypedLocaleResize.Piece)
  | [] => some []
  | .part p :: ps => do return p :: (← unwrap ps)
  | _ => none

end Read

def grouped : List Piece → Option Script
  | .part (.setup s) :: .stock :: tail => do
    return .ordinary s (← TypedLocaleResize.Read.actions (← Read.unwrap tail))
  | .part .save :: .part .helper :: tail => do
    let (left,tail) ← TypedLocaleResize.Read.callback true (← Read.unwrap tail)
    let (right,[.restore]) ← TypedLocaleResize.Read.callback false tail | none
    return .overridden left right
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 64 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.ArrayLocaleResize
