import Test262ArrayLines

/-! A byte-preserving extension of ArrayLines for block comments. Each
scan consumes through the first closing delimiter and records whether
a line terminator occurred. Quoted literal content never enters this
branch. A comment spanning the proposed cut triggers the full lexer. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayBlocks

def lineBreak (c : Char) := c == '\n' || c == '\r'

def block : List Char → Option (Nat × Bool × List Char)
  | [] => none
  | c :: cs =>
    if c = '*' ∧ cs.head? = some '/' then some (2,false,cs.tail)
    else do
      let (n,line,tail) ← block cs
      return (n+1,lineBreak c || line,tail)

inductive Comment : List Char → Nat → Bool → List Char → Prop
  | close : Comment ('*' :: '/' :: tail) 2 false tail
  | step : ¬ (c = '*' ∧ cs.head? = some '/') → Comment cs n line tail →
      Comment (c :: cs) (n+1) (lineBreak c || line) tail

variable {cs rest : List Char} {n : Nat} {line : Bool}

theorem Comment.run (ok : Comment cs n line rest) : block cs = some (n,line,rest) := by
  induction ok with
  | close => rfl
  | step before _ ih =>
    rw [block,ite_eq_right before,ih]; rfl

theorem block_iff : block cs = some (n,line,rest) ↔ Comment cs n line rest := by
  refine ⟨?_,Comment.run⟩
  induction cs generalizing n line with
  | nil => intro ok; cases ok
  | cons c cs ih =>
    rw [block]
    split
    · next ending =>
      obtain ⟨rfl,slash⟩ := ending
      cases cs with
      | nil => cases slash
      | cons d tail =>
        cases slash
        intro eq
        cases eq
        exact .close
    · next before =>
      intro ok
      obtain ⟨⟨k,br,tail⟩,scan,equal⟩ := Objects.Assign.bind_some_iff.mp ok
      cases equal
      exact .step before (ih scan)

theorem Comment.bytes (ok : Comment cs n line rest) : cs.length = n + rest.length := by
  induction ok with
  | close =>
    rw [List.length_cons,List.length_cons,Nat.add_comm 2]
  | step _ _ ih => rw [List.length_cons,ih,Nat.succ_add]

theorem Comment.unique {k : Nat} {flag : Bool} {tail : List Char}
    (a : Comment cs n line rest) (b : Comment cs k flag tail) :
    (n,line,rest) = (k,flag,tail) := Option.some.inj (a.run.symm.trans b.run)

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← ArrayLines.atom c cs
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

end JsProof.Test262.ArrayBlocks
