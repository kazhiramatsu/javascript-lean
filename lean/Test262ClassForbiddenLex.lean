import Test262RuntimeLex
import Test262Source

/-!
Method restrictions use the common Script lexer with three extra tokens.
Directive status belongs to the raw spelling. A string containing escaped
code units is never promoted to a Use Strict Directive.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

abbrev Tag := Runtime.Lexeme

inductive Atom where
  | regular (tag : Tag)
  | question
  | different
  | directive
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  item : Atom
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

namespace Lex
abbrev Input := Runtime.Input

inductive Part where
  | token (t : Atom)
  | trivia (line : Bool)

def directive (c : Char) (cs : Input) : Bool :=
  (c == '"' || c == '\'') && cs.take 11 == bytes "use strict" ++ [c]

def read (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '!', '=' :: '=' :: more => some (.token .different,more)
  | '?', '?' :: _ | '?', '.' :: _ => none
  | '?', _ => some (.token .question,cs)
  | _,_ => do
    if directive c cs then return (.token .directive,cs.drop 11)
    let (p,more) ← Runtime.Lex.read false line c cs
    match p with
    | .space hasLine => return (.trivia hasLine,more)
    | .symbol t => return (.token (.regular t),more)

def Part.after : Part → Bool
  | .trivia line => line
  | .token _ => false

def Part.emit (line : Bool) (ts : Tokens) : Part → Tokens
  | .token t => ⟨t,line⟩::ts
  | .trivia _ => ts

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (part,more) ← read line c cs
    let rest ← scan fuel part.after more
    return part.emit line rest

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | step {p : Part} : read line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c::cs) (p.emit line ts)

theorem scan_sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : read line c cs with
      | none => simp [scan,step] at h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,step,tail] at h
        | some us =>
          simp [scan,step,tail] at h
          subst ts
          exact .step step (ih tail)

theorem Scanned.unique {line cs xs ys} (h : Scanned line cs xs)
    (k : Scanned line cs ys) : xs = ys := by
  induction h generalizing ys with
  | done => cases k; rfl
  | step first _ ih =>
    cases k with
    | step other rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans other))
      rw [ih rest]
end Lex

def lexAll (body : String) : Result Tokens :=
  match Lex.scan ((bytes body).length+1) false (bytes body) with
  | none => reject "syntax" "unsupported method token"
  | some ts => .ok ts

theorem scanned {body ts} (ok : lexAll body = .ok ts) :
    Lex.Scanned false (bytes body) ts := by
  rw [lexAll] at ok
  split at ok
  · cases ok
  · rename_i found
    cases ok
    exact Lex.scan_sound found
end JsProof.Test262.Classes.Restricted
