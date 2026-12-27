import Test262NumeralValue
import Test262RuntimeLex
import Test262Source

/-!
A scanner for expressions with NumericLiterals. Keep the original ASCII
spelling until validation so unsupported numerals never silently turn
into NaN. Exponent signs are contiguous parts of a token. Separators,
out of range digits and adjacent identifier characters cannot disappear
at a token boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.Numeral
open Values

abbrev Tokens := Runtime.Tokens

namespace Scanner
open JsProof.Test262.Runtime (Input)

/-- Collect an entire possible literal. Invalid continuations go to
the numeral grammar together with the digits, never to a new token. -/
def tail (decimal : Bool) : Bool → Input → Input × Input
  | _, [] => ([],[])
  | sign, c :: cs =>
    if idPart c || c == '.' || (sign && (c == '+' || c == '-')) then
      let (chars,rest) := tail decimal (decimal && (c == 'e' || c == 'E')) cs
      (c :: chars,rest)
    else ([],c :: cs)

theorem complete (decimal sign : Bool) (cs : Input) :
    (tail decimal sign cs).1 ++ (tail decimal sign cs).2 = cs := by
  induction cs generalizing sign with
  | nil => rfl
  | cons c cs ih =>
    rw [tail]
    split
    · exact congrArg (c :: ·) (ih _)
    · rfl

def decimalForm (c : Char) (cs : Input) : Bool :=
  !(c == '0' && cs.head?.any (fun d =>
    d == 'x' || d == 'X' || d == 'b' || d == 'B' || d == 'o' || d == 'O'))

def start (c : Char) (cs : Input) : Bool :=
  digit c || (c == '.' && cs.head?.any digit)

def read (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  if start c cs then
    let (ds,rest) := tail (decimalForm c cs) false cs
    some (.symbol (.word (String.ofList (c :: ds))),rest)
  else match c,cs with
    | '!', '=' :: '=' :: rest => some (.symbol (.word "!=="),rest)
    | _, _ => Runtime.Lex.read false line c cs

namespace Stream

variable (readPart : Bool → Char → Input → Option (Runtime.Lex.Part × Input))

def scan : Nat → Bool → Input → Option Tokens
  | 0, _, _ => none
  | _+1, _, [] => some []
  | fuel+1, line, c :: cs => do
    let (part,rest) ← readPart line c cs
    return part.emit line (← scan fuel part.after rest)

inductive Scanned : Bool → Input → Tokens → Prop where
  | done (line) : Scanned line [] []
  | step {line c cs part rest ts} (token : readPart line c cs = some (part,rest))
      (more : Scanned part.after rest ts) : Scanned line (c :: cs) (part.emit line ts)

variable {readPart : Bool → Char → Input → Option (Runtime.Lex.Part × Input)}

theorem sound {fuel : Nat} {line : Bool} {cs : Input} {ts : Tokens}
    (h : scan readPart fuel line cs = some ts) : Scanned readPart line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done _
    | cons c cs =>
      rw [scan] at h
      cases first : readPart line c cs with
      | none => rw [first] at h; cases h
      | some pair =>
        obtain ⟨part,rest⟩ := pair
        rw [first] at h
        change (do
          let more ← scan readPart n part.after rest
          some (part.emit line more)) = some ts at h
        cases next : scan readPart n part.after rest with
        | none => rw [next] at h; cases h
        | some more =>
          rw [next] at h
          cases h
          exact .step first (ih next)

theorem Scanned.unique {line cs ts us}
    (a : Scanned readPart line cs ts) (b : Scanned readPart line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | step h _ ih =>
    cases b with
    | step h' b =>
      rw [h] at h'
      cases h'
      rw [ih b]

end Stream

abbrev scan := Stream.scan read
abbrev Scanned := Stream.Scanned read

theorem sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := Stream.sound h

theorem Scanned.unique {line cs ts us} (a : Scanned line cs ts) (b : Scanned line cs us) :
    ts = us := Stream.Scanned.unique a b

end Scanner

def lexAll (s : String) : Result Tokens :=
  match Scanner.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported numeric script"

theorem lexed_body {s : String} {ts : Tokens} (h : lexAll s = .ok ts) :
    Scanner.Scanned false (bytes s) ts := by
  unfold lexAll at h
  split at h
  next h' => cases h; exact Scanner.sound h'
  next => cases h

end JsProof.Test262.Numeral
