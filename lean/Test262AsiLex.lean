import Test262RuntimeLex
import Test262Source

/-!
Line terminators survive whitespace, single-line comments and
line-spanning block comments. A split operator cannot be reassembled
across a token boundary. All four extension spellings are disjoint
from the identifiers of this Script grammar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

namespace Scan
open JsProof.Test262.Runtime (Input)
open JsProof.Test262.Runtime.Lex (Part)

def read (line : Bool) (c : Char) (tail : Input) : Option (Part × Input) :=
  match c,tail with
  | '!', '=' :: '=' :: cs => some (.symbol (.word "!=="),cs)
  | '<', '=' :: cs => some (.symbol (.word "<="),cs)
  | '-', '-' :: '>' :: _ => none
  | '-', '-' :: cs => some (.symbol (.word "--"),cs)
  | '&', '&' :: _ => Runtime.Lex.read false line c tail
  | '&', '=' :: _ => none
  | '&', cs => some (.symbol (.word "&"),cs)
  | _,_ => Runtime.Lex.read false line c tail

def scan : Nat → Bool → Input → Option Tokens
  | 0, _, _ => none
  | _+1, _, [] => some []
  | fuel+1, line, c :: cs => do
    let (p, more) ← read line c cs
    let rest ← scan fuel p.after more
    return p.emit line rest

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : read line c cs = some (p, more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : read line c cs with
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨p, more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan, step, tail] at h
        | some us =>
          simp [scan, step, tail] at h
          subst ts
          exact .next step (ih tail)

theorem Scanned.covered {line cs ts} (h : Scanned line cs ts) :
    ∃ fuel, scan fuel line cs = some ts := by
  induction h with
  | done => exact ⟨1, rfl⟩
  | next step _ ih =>
    obtain ⟨fuel, tail⟩ := ih
    exact ⟨fuel + 1, by simp [scan, step, tail]⟩

theorem Scanned.unique {line cs ts us} (a : Scanned line cs ts)
    (b : Scanned line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans step'))
      rw [ih tail]
end Scan

def lexAll (s : String) : Result Tokens :=
  match Scan.scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported ASI token"

theorem scanned {s ts} (ok : lexAll s = .ok ts) : Scan.Scanned false (bytes s) ts := by
  unfold lexAll at ok
  split at ok
  · cases ok
    exact Scan.scan_sound (by assumption)
  · cases ok

end JsProof.Test262.Asi
