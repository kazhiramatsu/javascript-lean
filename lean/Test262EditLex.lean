import Test262CallbackLex

/-! Fast path for ordinary ASCII scripts with large diagnostic strings.
Read simple quotes and words once, maintaining byte offsets directly.
Comments, escapes, exponent forms and other symbols go through the
complete callback lexer, including all its rejection conditions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScan

def plain (q : Char) : List Char → Option (List Nat × List Char)
  | [] => none
  | c :: cs =>
    if c = q then some ([],cs)
    else if c.toNat < 128 ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' then do
      let (xs,rest) ← plain q cs
      return (c.toNat :: xs,rest)
    else none

def ident : List Char → List Char × List Char
  | [] => ([],[])
  | c :: cs =>
    if idPart c then
      let (word,rest) := ident cs
      (c :: word,rest)
    else ([],c :: cs)

def atom (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  if c = '\'' ∨ c = '"' then
    let (xs,rest) ← plain c cs
    return (.text xs,xs.length + 2,rest)
  if idPart c then
    let (word,rest) := ident cs
    let chars := c :: word
    if digit c then
      guard (word.all digit && (c != '0' || word.isEmpty))
      if let '.' :: ds := rest then
        let (more,tail) := ident ds
        guard (!more.isEmpty && more.all digit && tail.head? != some '.')
        let span := chars ++ '.' :: more
        let .ok [⟨.fraction coeff exp,0,false⟩] := Lex.lexAll (String.ofList span) | none
        return (.fraction coeff exp,span.length,tail)
      return (.decimal (chars.foldl (fun n d => n*10 + (d.toNat - 48)) 0),chars.length,rest)
    return (.word (String.ofList chars),chars.length,rest)
  match c,cs with
  | '=', '=' :: '=' :: rest => return (.equal true false,3,rest)
  | '!', '=' :: '=' :: rest => return (.equal true true,3,rest)
  | '=', '=' :: rest => return (.equal false false,2,rest)
  | '!', '=' :: rest => return (.equal false true,2,rest)
  | '=', '>' :: _ | '+', '+' :: _ | '-', '-' :: _ => none
  | '.', d :: _ => if digit d then none else some (.dot,1,cs)
  | _,_ =>
    let k : Lex.Kind ← match c with
      | '=' => pure .gt
      | '+' => pure (.sign false)
      | '-' => pure (.sign true)
      | ',' => pure .comma
      | ';' => pure .semi
      | ':' => pure .colon
      | '(' => pure .lp
      | ')' => pure .rp
      | '[' => pure .lb
      | ']' => pure .rb
      | '{' => pure .lc
      | '}' => pure .rc
      | _ => none
    return (k,1,cs)

def restricted : Lex.Tokens → Bool
  | ⟨.word "return",_,_⟩ :: _ | ⟨.word "throw",_,_⟩ :: _ => true
  | _ => false

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && restricted rev))
    let (kind,width,tail) ← atom c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

private def advance : List Char → Nat
  | [] => 0
  | c :: cs => if c = '\n' ∨ c = '\r' then 0 else advance cs + 1

-- Break only at a line terminator. Neither restricted keyword may
-- silently acquire a value or expression from the other side.
def cut (s : String) : Nat :=
  let k := s.utf8ByteSize / 2
  k + advance ((bytes s).drop k)

def chunks (s : String) : String × String :=
  let k := cut s
  let chars := bytes s
  if chars.all (fun c => c.toNat < 128) then
    (String.ofList (chars.take k),String.ofList (chars.drop k))
  else (s,"")

def first (a : String) : Option Lex.Tokens :=
  scan 0 false [] a.utf8ByteSize (bytes a)

def second (a b : String) : Option Lex.Tokens :=
  match bytes b with
  | [] => some []
  | c :: cs =>
    if c = '\n' ∨ c = '\r' then scan a.utf8ByteSize false [] b.utf8ByteSize (c :: cs)
    else none

def combine (s : String) : Option Lex.Tokens → Option Lex.Tokens → Result Lex.Tokens
  | some a,some b =>
    if restricted a.reverse && !b.isEmpty then CallbackScripts.lexAll s else .ok (a ++ b)
  | _,_ => CallbackScripts.lexAll s

-- A certificate proposes two text pieces. Their concatenation must be
-- the entire body. The fast path itself checks the lexical boundary.
def lexCut (a b s : String) : Result Lex.Tokens :=
  if s = a ++ b then combine s (first a) (second a b)
  else reject "syntax" "mismatched source pieces"

def lexAll (s : String) : Result Lex.Tokens :=
  let (a,b) := chunks s
  lexCut a b s

theorem lex_stages {s a b : String} {x y : Option Lex.Tokens} {ts : Lex.Tokens}
    (cutAt : s = a ++ b) (left : first a = x) (right : second a b = y)
    (joined : combine s x y = .ok ts) :
    lexCut a b s = .ok ts := by rw [lexCut,ite_eq_left cutAt,left,right,joined]

def boundary : List Char → Prop
  | [] => True
  | c :: _ => c = '\n' ∨ c = '\r'

private theorem after_advance (cs : List Char) : boundary (cs.drop (advance cs)) := by
  induction cs with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [advance]
    split
    · assumption
    · exact ih

theorem cut_boundary (s : String) :
    bytes s = (bytes s).take (cut s) ++ (bytes s).drop (cut s) ∧
    boundary ((bytes s).drop (cut s)) := by
  constructor
  · exact (List.take_append_drop _ _).symm
  · rw [cut]
    dsimp only
    rw [← List.drop_drop]
    exact after_advance _

theorem plain_body {q : Char} {cs rest : List Char} {xs : List Nat}
    (ok : plain q cs = some (xs,rest)) :
    ∃ inside : List Char, cs = inside ++ q :: rest ∧ xs = inside.map Char.toNat ∧
      ∀ c ∈ inside, c ≠ q ∧ c.toNat < 128 ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  induction cs generalizing xs with
  | nil => cases ok
  | cons c cs ih =>
    rw [plain] at ok
    split at ok
    · next eq =>
      subst c
      cases ok
      exact ⟨[],rfl,rfl,fun _ h => by cases h⟩
    · next ne =>
      split at ok
      · next ascii =>
        cases tail : plain q cs with
        | none => rw [tail] at ok; cases ok
        | some pair =>
          obtain ⟨ys,more⟩ := pair
          rw [tail] at ok
          cases ok
          obtain ⟨inside,body,units,valid⟩ := ih tail
          refine ⟨c :: inside,congrArg (List.cons c) body,congrArg (List.cons c.toNat) units,?_⟩
          intro x mem
          cases mem with
          | head => exact ⟨ne,ascii⟩
          | tail _ previous => exact valid x previous
      · cases ok

theorem ident_body (cs : List Char) :
    cs = (ident cs).1 ++ (ident cs).2 ∧
    ((ident cs).1.all idPart = true) ∧ ((ident cs).2.head?.any idPart = false) := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    rw [ident]
    cases valid : idPart c with
    | true =>
      exact ⟨congrArg (List.cons c) ih.1,by
        change (c :: (ident cs).1).all idPart = true
        rw [List.all_cons,valid,ih.2.1]
        rfl,ih.2.2⟩
    | false => exact ⟨rfl,rfl,valid⟩

theorem lex_cases {s a b : String} {ts : Lex.Tokens} (ok : lexCut a b s = .ok ts) :
    s = a ++ b ∧ (CallbackScripts.lexAll s = .ok ts ∨
      ∃ x y, first a = some x ∧ second a b = some y ∧
        (restricted x.reverse && !y.isEmpty) = false ∧ ts = x ++ y) := by
  unfold lexCut at ok
  split at ok
  · next exactBody =>
    refine ⟨exactBody,?_⟩
    unfold combine at ok
    split at ok
    · next x y left right =>
      cases stop : restricted x.reverse && !y.isEmpty with
      | false =>
        rw [stop] at ok
        cases ok
        exact .inr ⟨x,y,left,right,stop,rfl⟩
      | true =>
        rw [stop] at ok
        exact .inl ok
    · exact .inl ok
  · cases ok

theorem second_boundary {a b : String} {ts : Lex.Tokens}
    (ok : second a b = some ts) : boundary (bytes b) := by
  unfold second at ok
  cases cs : bytes b with
  | nil => exact True.intro
  | cons c tail =>
    rw [cs] at ok
    dsimp only at ok
    split at ok
    · next yes => exact yes
    · cases ok

end JsProof.Test262.ArrayScan
