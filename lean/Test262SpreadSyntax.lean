import IteratorSpreadTrace
import Test262AssignInputs

/-! Single closed scripts with spread in list, call or construction
position. The observation is separate from the expression and its effects.
The source grammar names its own closed bindings, with one deliberately
unresolvable name in a pristine Test262 Script realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Values

inductive Failure where
  | test | typeError | reference
  deriving Repr, DecidableEq, Lean.ToExpr

-- Closed bodies for the iterator method and the next method.
inductive Custom where
  | getterThrows | getterNull | callThrows | callNull
  | captureThrows | advanceThrows | advanceNull | doneThrows
  | valueThrows (done : Bool)
  | counted (start stop : Nat)
  deriving Repr, Lean.ToExpr

inductive Setup where
  | plain | source (items : List Nat) | custom (mode : Custom)
  deriving Repr, Lean.ToExpr

inductive Operand where
  | literal (items : List Nat)
  | source (assign : Bool)
  | iter | generator | missing
  deriving Repr, Lean.ToExpr

inductive Slot where
  | atom (n : Nat)
  | spread (operand : Operand)
  | missingObject (initial : Option Nat)
  deriving Repr, Lean.ToExpr

inductive Form where
  | array | apply | call | construct
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Test where
  | length (n : Nat)
  | index (i value : Nat)
  | alias
  deriving Repr, Lean.ToExpr

inductive Goal where
  | raises (expected : Failure)
  | returns (body : List Test) (bump expected : Nat)
  deriving Repr, Lean.ToExpr

structure Statement where
  setup : Setup
  form : Form
  slots : List Slot
  goal : Goal
  deriving Repr, Lean.ToExpr

-- Only unquoted * is mapped to bang, for the generator marker. Quoted
-- text remains untouched. Do not admit slash, comments or original !.
private def prepare : Nat → List Char → List Char → Option String
  | _, [], acc => some (String.ofList acc.reverse)
  | 0, _ :: _, _ => none
  | _+1, '!' :: _, _ | _+1, '/' :: _, _ => none
  | n+1, '*' :: cs, acc => prepare n cs ('!' :: acc)
  | n+1, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,rest) ← Text.quoted c cs
      prepare n rest ((cs.take (cs.length - rest.length)).reverse ++ c :: acc)
    else prepare n cs (c :: acc)

-- Recheck lexical units after rewriting, including the restricted
-- production return [no LineTerminator here] Expression.
private def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.dot,i,_⟩ :: ⟨.dot,j,_⟩ :: ⟨.dot,k,_⟩ :: ts
  | ⟨.gt,i,_⟩ :: ⟨.gt,j,_⟩ :: ⟨.gt,k,_⟩ :: ts =>
    decide (i+1 = j ∧ j+1 = k) && boundaries ts
  | ⟨.sign false,i,_⟩ :: ⟨.gt,j,_⟩ :: ts => decide (i+1 = j) && boundaries ts
  | ⟨.decimal n,_,_⟩ :: ts => decide (n ≤ 9007199254740991) && boundaries ts
  | _ :: ts => boundaries ts

def lexAll (body : String) : Result Source.Tokens := do
  let cs := bytes body
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII source"
  let some rewritten := prepare cs.length cs [] | reject "syntax" "unsupported spread script"
  let ts ← Assignments.lexAll rewritten
  if !boundaries ts then reject "syntax" "restricted token or out-of-range integer"
  return ts

end JsProof.Test262.SpreadScripts
