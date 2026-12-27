import Test262EditLex

/-! The array Script fast path with line comments and escaped strings.
Words and punctuation share ArrayScan.atom. Escapes use Text.quoted.
A block comment or an incomplete token selects the existing full lexer.
The line check before combining pieces is preserved. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayLines
open Values

def comment (pos : Nat) : List Char → Nat × List Char
  | [] => (pos, [])
  | c :: cs =>
    if c = '\n' ∨ c = '\r' then (pos, c :: cs)
    else comment (pos+1) cs

theorem comment_end (pos : Nat) (cs : List Char) :
    ArrayScan.boundary (comment pos cs).2 ∧
    (comment pos cs).1 + (comment pos cs).2.length = pos + cs.length := by
  induction cs generalizing pos with
  | nil => exact ⟨True.intro,rfl⟩
  | cons c cs ih =>
    rw [comment]
    split
    · next yes => exact ⟨yes,rfl⟩
    · exact ⟨(ih (pos+1)).1,(ih (pos+1)).2.trans (Nat.add_right_comm pos 1 cs.length)⟩

def atom (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match ArrayScan.atom c cs with
  | some v => some v
  | none => do
    let (text,rest) ← Text.quoted c cs
    return (.text text,(cs.length - rest.length) + 1,rest)

theorem escape_iff {c : Char} {cs rest : List Char} {text : Text} {width : Nat}
    (fallback : ArrayScan.atom c cs = none) :
    atom c cs = some (.text text,width,rest) ↔
    Text.Characters c cs text rest ∧ (c = '\'' ∨ c = '"') ∧
      width = (cs.length - rest.length) + 1 := by
  rw [atom,fallback]
  cases eq : Text.quoted c cs with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨matched,q,_⟩
      have e := Text.quoted_iff.mpr ⟨q,matched⟩
      rw [eq] at e
      cases e
  | some pair =>
    obtain ⟨s,tail⟩ := pair
    constructor
    · intro h
      cases h
      exact ⟨(Text.quoted_iff.mp eq).2,(Text.quoted_iff.mp eq).1,rfl⟩
    · rintro ⟨matched,q,rfl⟩
      have e := Text.quoted_iff.mpr ⟨q,matched⟩
      rw [eq] at e
      cases e
      rfl

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := comment (pos+2) cs
    scan next line rev n rest
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def initial (n : Nat) (s : String) : Option Lex.Tokens := do
  let cs := bytes s
  guard (cs.all (fun c => c.toNat < 128))
  scan 0 false [] n cs

def continuation (offset fuel : Nat) (s : String) : Option Lex.Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (cs.all (fun d => d.toNat < 128))
    scan offset false [] fuel (c :: cs)

def first (a : String) := initial a.utf8ByteSize a
def second (a b : String) := continuation a.utf8ByteSize b.utf8ByteSize b

theorem first_width {a : String} {m : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (left : initial m a = ts) : first a = ts := by
  rw [first,size,left]

theorem second_offset {a b : String} {m n : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (width : b.utf8ByteSize = n)
    (right : continuation m n b = ts) : second a b = ts := by
  rw [second,size,width,right]

def lexCut (a b s : String) : Result Lex.Tokens :=
  if s = a ++ b then ArrayScan.combine s (first a) (second a b)
  else reject "syntax" "mismatched source pieces"

def lexAll (s : String) : Result Lex.Tokens :=
  let (a,b) := ArrayScan.chunks s
  lexCut a b s

theorem lex_stages {s a b : String} {x y : Option Lex.Tokens} {ts : Lex.Tokens}
    (cutAt : s = a ++ b) (left : first a = x) (right : second a b = y)
    (joined : ArrayScan.combine s x y = .ok ts) :
    lexCut a b s = .ok ts := by rw [lexCut,ite_eq_left cutAt,left,right,joined]

end JsProof.Test262.ArrayLines
