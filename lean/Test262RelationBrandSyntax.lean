import Test262ClassInit
import Test262PrivateScopeResolve
import Test262RuntimeLex
import Test262ComputedAccessFlow
import Test262Source

/-!
A private identifier is a single contiguous token. The token after return retains its line-terminator flag. A separate token is reserved for the shift-expression fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

inductive Token where
  | basic (tok : Runtime.Token)
  | hidden (name : String) (line : Bool)
  | shift
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token
abbrev Tag := Runtime.Lexeme

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'#'::c::cs => do
    let (.symbol (.word name),t) ← Runtime.Lex.read false false c cs | none
    pure (.hidden name line::(← scan n false t))
  | n+1,_,'<'::'<'::t => do pure (.shift::(← scan n false t))
  | n+1,line,c::cs => do
    let (piece,t) ← Runtime.Lex.read false line c cs
    let rest ← scan n piece.after t
    match piece with
    | .space _ => pure rest
    | .symbol tok => pure (.basic ⟨tok,line⟩::rest)

def lex (s : String) : Result Tokens :=
  match scan s.utf8ByteSize true (bytes s) with
  | none => reject "unsupported-token" "private name membership"
  | some ts => .ok ts

inductive Kind where
  | field | method | accessor
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.label : Kind → String
  | .field => "field"
  | .method => "method"
  | .accessor => "accessor"

inductive Form where
  | direct (kind : Kind) (nested : Bool)
  | ordinaryAwait
  | iterator (hidden : Bool)
  | ordinaryYield
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Source where
  | literal (hasEmptyKey : Bool)
  | instance (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Counter where
  | single | parent | child
  deriving Repr, DecidableEq, Lean.ToExpr

def Counter.name : Counter → String
  | .single => "count"
  | .parent => "parentCount"
  | .child => "childCount"

inductive Probe where
  | answer (source : Source) (expected : Bool)
  | counter (which : Counter) (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  form : Form
  probes : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

end JsProof.Test262.RelationBrand
