import Test262RelationOrder

/-!
Direct eval with a closed expression and dynamic ordinary function creation. Nested sources remain data in the proposal, which is bound by equality to independently decoded string values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationCode
open Values (Text Datum Number)
open RelationOrder (Statement Operator Binary Body Term Atom Store V key units read write)

abbrev Tokens := RelationOrder.Tokens
abbrev Token := RelationOrder.Token

/-- The only short-circuit test is failure1 || failure2. A genuine &&
    never shares this token. String values and comments go through the
    normal reader before punctuation is inspected again. -/
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'|'::'|'::cs => do
    pure (.standard ⟨.both,line⟩::(← scan n false cs))
  | n+1,_,'!'::'='::'='::cs => do pure (.notEqual::(← scan n false cs))
  | n+1,line,c::cs => do
    let (part,t) ← Runtime.Lex.read false line c cs
    let rest ← scan n part.after t
    match part with
    | .space _ => pure rest
    | .symbol .both => none
    | .symbol k => pure (.standard ⟨k,line⟩::rest)

def lex (s : String) : Result Tokens :=
  match scan s.utf8ByteSize true (bytes s) with
  | none => reject "unsupported-token" "dynamic relational expression"
  | some ts => .ok ts

structure Probe where
  source : Text
  expected : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Creation where
  | construct
  | call (args : List Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Change where
  | set (value : Datum)
  | inheritObject
  | property (field : String) (value : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Op where
  | base (st : Statement)
  | edit (change : Change)
  | both (id : String) (name : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Factory where
  name : String
  how : Creation
  rest : List Op
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | direct (calls : List Probe)
  | factory (f : Factory)
  deriving Repr, DecidableEq, Lean.ToExpr

end JsProof.Test262.RelationCode
