import ObjectCopyOrder
import Test262CopyHelper
import Test262SpreadSyntax

/-! Object-literal spread in the argument position of a direct call,
an apply invocation on a singleton array, or a constructor invocation.
Global names and unobservable prototype members stay outside the closed
record vocabulary. Helper use is checked against the file profile. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Values

abbrev V := Objects.Value
abbrev Form := SpreadScripts.Form

inductive Profile where
  | plain | properties | compare
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Literal where
  | integer (n : Nat)
  | negativeZero
  | text (s : Text)
  | flag (b : Bool)
  | undef | null
  deriving Repr, Lean.ToExpr

inductive Input where
  | constant (lit : Literal)
  | ref (name : String)
  | symbol (label : Text)
  deriving Repr, Lean.ToExpr

inductive Name where
  | text (key : Text)
  | namedSymbol
  | fresh (label : Text)
  deriving Repr, Lean.ToExpr

inductive Getter where
  | read (lit : Literal)
  | count
  | mark
  | push (lit : Literal)
  | change (name : String) (erase : Text) (writes : List (Text × Literal))
  deriving Repr, Lean.ToExpr

inductive Member where
  | data (value : Input)
  | accessor (body : Getter)
  deriving Repr, Lean.ToExpr

inductive Entry where
  | define (key : Text) (v : Member)
  | spread (x : Input)
  deriving Repr, Lean.ToExpr

structure Property where
  member : Member
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

inductive Setup where
  | flag (initial : Bool)
  | count (initial : Nat)
  | log
  | symbol (label : Text)
  | record (id : String) (entries : List Entry)
  | define (id : String) (name : Name) (p : Property)
  | store (id : String) (value : Literal)
  deriving Repr, Lean.ToExpr

inductive Observation where
  | property (id : String) (key : Name)
  | symbolText (key : Text)
  | keyCount (id : String)
  | owns (id : String) (key : Name)
  | flag | count
  deriving Repr, Lean.ToExpr

inductive Test where
  | same (x : Observation) (expected : Literal)
  | identical (x : Observation) (id : String)
  | verify (name : Text) (p : Property)
  | compare (items : List Literal)
  deriving Repr, Lean.ToExpr

structure Statement where
  setup : List Setup
  form : Form
  entries : List Entry
  body : List Test
  bump : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

-- Rewrite only the complete increment token, preserving byte offsets and
-- retaining quoted text. Original ! and slash have no use in the profile.
private def prepare : Nat → List Char → List Char → Option String
  | _, [], acc => some (String.ofList acc.reverse)
  | 0, _ :: _, _ => none
  | _+1, '!' :: _, _ | _+1, '/' :: _, _ => none
  | n+1, '+' :: '+' :: cs, acc => prepare n cs (' ' :: '!' :: acc)
  | n+1, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,rest) ← Text.quoted c cs
      prepare n rest ((cs.take (cs.length - rest.length)).reverse ++ c :: acc)
    else prepare n cs (c :: acc)

-- Insert a semicolon only when a line break separates a completed call
-- from a fresh assertion or the final counter update.
private def insertion (t : Source.Token) (next tail : Source.Tokens) : Source.Tokens :=
  match t.kind,next with
  | .rp,⟨.word id,pos,true⟩ :: _ =>
    if id = "assert" ∨ id = "verifyProperty" ∨ id = "callCount" then
      ⟨.semi,pos,true⟩ :: tail
    else tail
  | _,_ => tail

private def separate : Source.Tokens → Source.Tokens
  | [] => []
  | t :: rest => t :: insertion t rest (separate rest)

private def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.dot,i,_⟩ :: ⟨.dot,j,_⟩ :: ⟨.dot,k,_⟩ :: ts =>
    decide (i+1 = j ∧ j+1 = k) && boundaries ts
  | ⟨.sign false,i,_⟩ :: ⟨.gt,j,_⟩ :: ts => decide (i+1 = j) && boundaries ts
  | ⟨.decimal n,_,_⟩ :: ts => decide (n ≤ 9007199254740991) && boundaries ts
  | _ :: ts => boundaries ts

def lexAll (body : String) : Result Source.Tokens := do
  let cs := bytes body
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII source"
  let some rewritten := prepare cs.length cs [] | reject "syntax" "unsupported object spread"
  let ts ← Assignments.lexAll rewritten
  if !boundaries ts then reject "syntax" "restricted token or out-of-range integer"
  return separate ts

end JsProof.Test262.CopyScripts
