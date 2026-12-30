import Test262IntlDurationTimeLex

/-!
Replay one lexical segment at a time with the **whole** remaining byte sequence.
A boundary has no lexical effect. In particular this cannot silently split a
comment, quoted literal, identifier, numeric separator or return line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


namespace Cut
open IntlDurationTime (read title scan)
open JsProof.Test262.Runtime (Tokens)
open Runtime.Lex (Part)

def next (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  if c = '`' then do
    let (word,tail) ← title cs
    return (.symbol word,tail)
  else read line c cs

theorem step {line c cs part tail} (h : next line c cs = some (part,tail))
    {fuel ts} (done : scan fuel part.after tail = some ts) :
    scan (fuel+1) line (c::cs) = some (part.emit line ts) := by
  unfold next at h
  split at h
  · subst c
    cases t : title cs with
    | none => rw [t] at h; cases h
    | some v =>
      obtain ⟨word,more⟩ := v
      rw [t] at h
      cases h
      rw [scan,t]
      change scan fuel false tail = some ts at done
      change (do let rest ← scan fuel false tail; return (Runtime.Token.mk word line)::rest) = _
      rw [done]; rfl
  · rename_i no
    rw [scan.eq_4 line fuel c cs no,h]
    change (do let rest ← scan fuel part.after tail; return part.emit line rest) = _
    rw [done]; rfl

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

theorem continueAt {n line cs p} (h : run n line cs = some p)
    {fuel ts} (tail : scan fuel p.line p.tail = some ts) :
    scan (fuel+n) line cs = some (p.tokens ++ ts) := by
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
          let d ← run n part.after more
          return { d with tokens := part.emit line d.tokens }) = some p at h
        cases k : run n part.after more with
        | none => rw [k] at h; cases h
        | some d =>
          rw [k] at h
          cases h
          have joined := step t (ih k tail)
          cases part <;> exact joined


def slice (n : Nat) (line : Bool) (s : String) := run n line (bytes s)
def result (line : Bool) (s : String) (ts : Tokens) : Option Piece :=
  some ⟨line,bytes s,ts⟩
def complete (fuel : Nat) (line : Bool) (s : String) (ts : Tokens) : Prop :=
  scan fuel line (bytes s) = some ts

theorem eof (fuel : Nat) (line : Bool) : complete fuel line "" [] := by
  unfold complete
  change scan fuel line [] = _
  rw [scan]

theorem append (n : Nat) (line : Bool) (s : String)
    (line' : Bool) (s' : String) (xs : Tokens) (fuel : Nat) (ys : Tokens)
    (proof : slice n line s = result line' s' xs) (done : complete fuel line' s' ys) :
    complete (fuel+n) line s (xs ++ ys) :=
  continueAt (p := ⟨line',bytes s',xs⟩) proof done

theorem finish (s : String) (ts : Tokens)
    (le : decide (s.utf8ByteSize > 16384) = false)
    (checked : complete (s.utf8ByteSize+1) false s ts) :
    IntlDurationTime.lexAll s = .ok ts := by
  unfold complete at checked
  unfold IntlDurationTime.lexAll
  rw [ite_eq_right (of_decide_eq_false le), checked]

end Cut
end JsProof.Test262.IntlDurationSplit
