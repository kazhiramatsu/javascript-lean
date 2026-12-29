import Test262IteratorMappedCalls
import Test262IteratorRows
import ObjectIteratorHTMLDDA

/-! Keep numeric 0, -0 and 0n distinct through the lexical phase.
Only the digit string 0 immediately followed by n is added to the
ordinary Script grammar. In particular, 0 n is two different tokens. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorHTMLDDA
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)

inductive Atom where
  | primitive (d : Values.Datum)
  | array | object | host
  | binding (name : String)
  deriving Repr, Lean.ToExpr

inductive Query where
  | every | someTrue | find
  deriving Repr, Lean.ToExpr

def Query.method : Query → IteratorPlan.Method
  | .every => .every
  | .someTrue => .some
  | .find => .find

inductive Command where
  | bindName (name : String) (x : Atom)
  | compare (q : Query) (x wanted : Atom)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '0','n' :: cs => do
    guard (!cs.head?.any idPart)
    return (.symbol (.word "0n"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported iterator predicate token"
  return ts

def identifier (s : String) := BoundInvocation.identifier s &&
  !["assert","NaN","undefined","Infinity","$262"].contains s

def atom (bound : List String) : Reader Atom
  | .lb :: .rb :: t => some (.array,t)
  | .lc :: .rc :: t => some (.object,t)
  | .word "$262" :: .dot :: .word "IsHTMLDDA" :: t => some (.host,t)
  | .word "0n" :: t => some (.primitive (.big 0),t)
  | .word "NaN" :: t => some (.primitive (.number .nan),t)
  | .minus :: .number n :: t => some (.primitive (.number (Values.Number.ofNat n).negate),t)
  | ts => do
    if let some (v,t) := BoundInvocation.scalar ts then return (.primitive v,t)
    let .word x :: t := ts | none
    guard (bound.contains x)
    return (.binding x,t)

end JsProof.Test262.IteratorHTMLDDA
