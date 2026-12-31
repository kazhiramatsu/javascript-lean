import Test262RuntimeLex

/-!
A reusable lexical boundary rule for profiles using Runtime.Lex.Part.
Check each segment in the context of its complete, unmodified suffix and
carry line-terminator information across boundaries. The final certificate
is an equality for the original unsplit deterministic scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleCut
open JsProof.Test262.Runtime (Tokens)
open Runtime.Lex (Part)

abbrev Step := Bool → Char → List Char → Option (Part × List Char)
variable (next : Step)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,rest) ← next line c cs
    let ts ← scan fuel part.after rest
    return part.emit line ts

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "Locale script exceeds size limit"
  else match scan next (s.utf8ByteSize+1) false (bytes s) with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported Locale script token"

theorem step {line c cs part tail} (h : next line c cs = some (part,tail))
    {fuel ts} (done : scan next fuel part.after tail = some ts) :
    scan next (fuel+1) line (c::cs) = some (part.emit line ts) := by
  rw [scan,h]
  change (do let rest ← scan next fuel part.after tail; return part.emit line rest) = _
  rw [done];rfl

structure Piece where
  line : Bool
  tail : List Char
  tokens : Tokens

def run : Nat → Bool → List Char → Option Piece
  | 0,line,cs => some ⟨line,cs,[]⟩
  | _+1,_,[] => none
  | n+1,line,c::cs => do
    let (part,more) ← next line c cs
    let done ← run n part.after more
    return { done with tokens := part.emit line done.tokens }

theorem continueAt {n line cs p} (h : run next n line cs = some p)
    {fuel ts} (tail : scan next fuel p.line p.tail = some ts) :
    scan next (fuel+n) line cs = some (p.tokens ++ ts) := by
  induction n generalizing line cs p with
  | zero => cases h; exact tail
  | succ n ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      rw [run] at h
      cases t : next line c cs with
      | none => rw [t] at h; cases h
      | some pair =>
        obtain ⟨part,more⟩ := pair
        rw [t] at h
        change (do
          let d ← run next n part.after more
          return { d with tokens := part.emit line d.tokens }) = some p at h
        cases k : run next n part.after more with
        | none => rw [k] at h; cases h
        | some d =>
          rw [k] at h
          cases h
          have joined := step next t (ih k tail)
          cases part <;> exact joined


def slice (n : Nat) (line : Bool) (s : String) := run next n line (bytes s)
def result (line : Bool) (s : String) (ts : Tokens) : Option Piece :=
  some ⟨line,bytes s,ts⟩
def complete (fuel : Nat) (line : Bool) (s : String) (ts : Tokens) : Prop :=
  scan next fuel line (bytes s) = some ts

theorem eof (fuel : Nat) (line : Bool) : complete next fuel line "" [] := by
  unfold complete
  change scan next fuel line [] = _
  rw [scan]

theorem append (n : Nat) (line : Bool) (s : String)
    (line' : Bool) (s' : String) (xs : Tokens) (fuel : Nat) (ys : Tokens)
    (proof : slice next n line s = result line' s' xs) (done : complete next fuel line' s' ys) :
    complete next (fuel+n) line s (xs ++ ys) :=
  continueAt next (p := ⟨line',bytes s',xs⟩) proof done


theorem finish (s : String) (ts : Tokens)
    (le : decide (s.utf8ByteSize > 16384) = false)
    (checked : complete next (s.utf8ByteSize+1) false s ts) :
    lexAll next s = .ok ts := by
  unfold complete at checked
  unfold lexAll
  rw [ite_eq_right (of_decide_eq_false le),checked]

end JsProof.Test262.IntlLocaleCut
