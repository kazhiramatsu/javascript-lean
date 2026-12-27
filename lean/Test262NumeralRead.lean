import Test262NumeralLex
import Test262GlobalNames

/-! Complete Script grammar for literal comparisons. Unary operators
are separate tokens. A word beginning with an exponent marker is an
identifier reference, including when followed by a binary + or -. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.Numeral
open Values
open JsProof.Test262.Runtime (Lexeme)

inductive Sign where
  | none | plus | minus
  deriving Lean.ToExpr

structure Term where
  sign : Sign
  raw : Text
  deriving Lean.ToExpr

inductive Observation where
  | sameValue | throwIfDifferent
  deriving Lean.ToExpr

inductive Statement where
  | compare (kind : Observation) (lhs rhs : Term)
  | unbound (name : String) (op : Sign) (rhs : Option Term)
  deriving Lean.ToExpr

abbrev Program := List Statement

namespace Read
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def sign : Tokens → Sign × Tokens
  | ⟨.minus,_⟩ :: t => (.minus,t)
  | ⟨.plus,_⟩ :: t => (.plus,t)
  | t => (.none,t)

def term : Reader Term := fun ts => do
  let (op,t) := sign ts
  let ⟨.word raw,_⟩ :: rest := t | none
  let c :: cs := bytes raw | none
  guard (Scanner.start c cs)
  return (⟨op,(c :: cs).map Char.toNat⟩,rest)

def same (ts : Tokens) : Option (Statement × Tokens) := do
  let (lhs,t) ← term ts
  let ⟨.comma,_⟩ :: t := t | none
  let (rhs,t) ← term t
  let t := match t with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
    | rest => rest
  let ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: rest := t | none
  return (.compare .sameValue lhs rhs,rest)

def conditional (ts : Tokens) : Option (Statement × Tokens) := do
  let (lhs,t) ← term ts
  let ⟨.word "!==",_⟩ :: t := t | none
  let (rhs,t) ← term t
  let ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ ::
    ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ ::
    ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest := t | none
  return (.compare .throwIfDifferent lhs rhs,rest)

/-- Limit the free identifier to an exponent-like name. This excludes
function-local bindings such as arguments and all reserved words. -/
def exponentName (s : String) : Bool :=
  match bytes s with
  | c :: cs => (c == 'e' || c == 'E') && cs.all digit
  | [] => false

def reference (ts : Tokens) : Option (Statement × Tokens) := do
  let ⟨.word "ReferenceError",_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.word x,_⟩ :: t := ts | none
  guard (exponentName x)
  let (op,t) := sign t
  let (arg,t) ← match op with
    | .none => some ((none : Option Term),t)
    | _ => do
      let (rhs,t) ← term t
      pure (some rhs,t)
  let t := match t with
    | ⟨.semi,_⟩ :: rest => rest
    | rest => rest
  let ⟨.rc,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: rest := t | none
  return (.unbound x op arg,rest)

def statement : Reader Statement
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: ts => conditional ts
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => same ts
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: ⟨.lp,_⟩ :: ts => reference ts
  | _ => none

def sequence : Nat → Tokens → Option Program
  | 0, _ => none
  | _+1, [] => some []
  | fuel+1, ts => do
    let (s,rest) ← statement ts
    return s :: (← sequence fuel rest)
end Read

def parse : Tokens → Option Program
  | [] => none
  | ts => Read.sequence (ts.length+1) ts

end JsProof.Test262.Numeral
