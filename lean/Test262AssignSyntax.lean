import Test262Arrow
import ValueDomain

/-! Restricted Script syntax for the Object.assign profile. The grammar
keeps references, source order, descriptor flags and assertions separate
from their evaluation. Comments are accepted between complete tokens. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Assignments
open Values

private inductive Trivia where
  | code | line | block

-- This profile uses only ASCII source. Spaces replace non-line-break
-- comment text, preventing token fusion across a comment boundary.
private def erase : Nat → Trivia → List Char → List Char → Option String
  | _, .block, [], _ => none
  | _, _, [], acc => some (String.ofList acc.reverse)
  | 0, _, _ :: _, _ => none
  | n+1, .line, c :: cs, acc =>
    if c = '\n' ∨ c = '\r' then erase n .code cs (c :: acc)
    else erase n .line cs (' ' :: acc)
  | n+1, .block, '*' :: '/' :: cs, acc => erase n .code cs (' ' :: ' ' :: acc)
  | n+1, .block, c :: cs, acc =>
    erase n .block cs ((if c = '\n' ∨ c = '\r' then c else ' ') :: acc)
  | n+1, .code, '/' :: '/' :: cs, acc => erase n .line cs (' ' :: ' ' :: acc)
  | n+1, .code, '/' :: '*' :: cs, acc => erase n .block cs (' ' :: ' ' :: acc)
  | n+1, .code, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,rest) ← Text.quoted c cs
      erase n .code rest ((cs.take (cs.length - rest.length)).reverse ++ c :: acc)
    else erase n .code cs (c :: acc)

def sameLine : Source.Tokens → Bool
  | [] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => sameLine ts

def lexAll (body : String) : Result Source.Tokens := do
  let cs := bytes body
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII source"
  let some cleaned := erase cs.length .code cs [] | reject "syntax" "unterminated literal or comment"
  let ts ← Arrow.lexAll cleaned
  if !sameLine ts then reject "syntax" "line break after throw"
  return ts

-- Expose the existing scans separately so large source files need only
-- one scan per kernel reduction. All three scans consume exactly
-- the output of the preceding pass.
def stripComments (body : String) : Option String :=
  let cs := bytes body
  erase cs.length .code cs []

theorem lex_stages {body stripped rewritten : String} {ts : Source.Tokens}
    (ascii : (bytes body).all (fun c => c.toNat < 128) = true)
    (clean : stripComments body = some stripped)
    (rewrite : Arrow.prepare stripped = some rewritten)
    (scan : Source.lexAll rewritten = .ok ts)
    (arrows : ts.all Arrow.adjacent = true)
    (throws : sameLine ts = true) : lexAll body = .ok ts := by
  have arrow : Arrow.lexAll stripped = .ok ts := by
    unfold Arrow.lexAll
    rw [rewrite]
    simp only [scan, arrows, ite_true]
  unfold lexAll
  change (if !((bytes body).all (fun c => c.toNat < 128)) then _ else _) = _
  rw [ascii]
  unfold stripComments at clean
  rw [clean]
  change (Arrow.lexAll stripped >>= _) = _
  rw [arrow]
  simp only [bind, Except.bind, throws]
  rfl

inductive Atom where
  | constant (v : Datum)
  | named (id : String)
  | symbol (label : Option Text)
  deriving Repr, Lean.ToExpr

inductive Name where
  | string (s : Text)
  | symbol (id : String)
  | fresh
  deriving Repr, Lean.ToExpr

inductive Member where
  | data (a : Atom) (writable : Bool)
  | getEmpty
  | getThrows
  | setThrows
  | setVar (id : String) (raises : Bool)
  | getLog (message : Text)
  deriving Repr, Lean.ToExpr

structure Entry where
  key : Name
  member : Member
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

inductive Primary where
  | atom (x : Atom)
  | object (entry : Option Entry)
  | singleton (x : Atom)
  deriving Repr, Lean.ToExpr

inductive Integrity where
  | prevent | seal | freeze
  deriving Repr, Lean.ToExpr

inductive Input where
  | base (p : Primary)
  | restrict (op : Integrity) (p : Primary)
  | define (p : Primary) (entry : Entry)
  deriving Repr, Lean.ToExpr

structure Assignment where
  target : Input
  sources : List Input
  deriving Repr, Lean.ToExpr

inductive Use where
  | ignore
  | declare (id : String)
  | store (id : String)
  | throws (typeError : Bool)
  deriving Repr, Lean.ToExpr

inductive Observation where
  | variableRef (id : String)
  | access (id : String) (key : Name)
  | typeOf (id : String)
  | valueOf (id : String)
  | toString (id : String)
  | ownNamesLength (id : String)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (id : String) (input : Input)
  | effect (input : Input)
  | invoke (action : Assignment) (use : Use)
  | same (observed : Observation) (expected : Atom)
  | absent (id : String) (key : Text)
  | startLog
  | compare (expected : List Text)
  deriving Repr, Lean.ToExpr

def localName (id : String) : Bool :=
  ["target","target1","target2","source","result","value1","value2","sym","sym1","sym2"].contains id

def ascii (s : String) : Text := (bytes s).map Char.toNat

end JsProof.Test262.Assignments
