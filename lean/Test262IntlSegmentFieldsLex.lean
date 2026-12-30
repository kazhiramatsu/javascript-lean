import Test262IntlDateFractionSyntax

/-!
Read precise code-unit strings via Runtime and retain line boundaries for constructor ASI and postfix increments. Recognize only the five no-side-effect message templates. Cut certificates retain full remaining bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentFields
open Values


open IntlDateFraction (extra)
open Runtime.Lex (Part)
abbrev Tokens := Runtime.Tokens

def template (msg : String) := "`" ++ msg ++ "`"
def lead := "granularity: ${granularity} input: ${input} containing(${index})"
def suffixes := [" index >= 0"," index"," input"," isWordLike should be undefined"]
def tailTitle (msg : String) := "${msg}" ++ msg

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '>','='::more => some (.symbol (.word ">="),more)
  | '>',_ => some (.symbol (.word ">"),cs)
  | '`',_ =>
    let raw := c::cs
    extra (template lead) raw <|>
      suffixes.findSome? (fun k => extra (template (tailTitle k)) raw)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,tail) ← read line c cs
    let rest ← scan fuel part.after tail
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "Segmenter table too large"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
    | none => reject "syntax" "unsupported Segmenter table token"
    | some ts => .ok ts

namespace Cut
def next := read

theorem step {line c cs part tail} (h : next line c cs = some (part,tail))
    {fuel ts} (done : scan fuel part.after tail = some ts) :
    scan (fuel+1) line (c::cs) = some (part.emit line ts) := by
  unfold next at h
  rw [scan,h]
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
    IntlSegmentFields.lexAll s = .ok ts := by
  unfold complete at checked
  unfold IntlSegmentFields.lexAll
  rw [ite_eq_right (of_decide_eq_false le), checked]

end Cut

end JsProof.Test262.IntlSegmentFields
