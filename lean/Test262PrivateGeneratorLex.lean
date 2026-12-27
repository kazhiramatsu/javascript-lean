import Test262Field

/-!
Private names include ASCII, U+2118, U+200C and U+200D. Preserve
escape information for public keywords, restrict joiners to identifier
continuations, and keep line breaks for both return and yield.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

/-- Only ordinary tokens can be passed to the public-field reader.
    The initial hash and its IdentifierName form one private token. -/
inductive Token where
  | visible (t : Fields.Token)
  | hidden (name : String) (line : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token
abbrev Kind := Fields.Kind
private def punctuation : Char → Option Kind
  | '[' => some .lb
  | ']' => some .rb
  | '{' => some .lc
  | '}' => some .rc
  | '(' => some .lp
  | ')' => some .rp
  | ',' => some .comma
  | ';' => some .semi
  | '.' => some .dot
  | '=' => some .assign
  | '*' => some .star
  | '!' => some .bang
  | ':' => some .colon
  | _ => none

private def digits (n : Nat) : List Char → Nat × List Char
  | [] => (n,[])
  | c :: cs => if digit c then digits (n*10+(c.toNat-48)) cs else (n,c :: cs)

private def letter (first : Bool) : List Char → Option (Char × Bool × List Char)
  | '\\' :: 'u' :: '{' :: '6' :: 'F' :: '}' :: rest => some ('o',true,rest)
  | '\\' :: 'u' :: '2' :: '1' :: '1' :: '8' :: rest => some (Char.ofNat 0x2118,true,rest)
  | '\\' :: 'u' :: '2' :: '0' :: '0' :: 'C' :: rest =>
    if first then none else some (Char.ofNat 0x200c,true,rest)
  | '\\' :: 'u' :: '2' :: '0' :: '0' :: 'D' :: rest =>
    if first then none else some (Char.ofNat 0x200d,true,rest)
  | c :: rest =>
    if (if first then idStart c else idPart c) then some (c,false,rest)
    else if c.toNat = 0xe2 then do
      let b :: d :: tail := rest | none
      if b.toNat = 0x84 ∧ d.toNat = 0x98 then return (Char.ofNat 0x2118,false,tail)
      guard (!first && b.toNat == 0x80 && (d.toNat == 0x8c || d.toNat == 0x8d))
      return (Char.ofNat (0x200c + (d.toNat - 0x8c)),false,tail)
    else none
  | [] => none

private def letters (rev : List Char) (escaped : Bool) :
    Nat → List Char → Option (String × Bool × List Char)
  | 0, _ => none
  | n+1, input =>
    match letter rev.isEmpty input with
    | some (c,changed,rest) => letters (c :: rev) (escaped || changed) n rest
    | none =>
      if rev.isEmpty || input.head?.any (fun c => c == '\\' || c.toNat ≥ 128) then none
      else some (String.ofList rev.reverse,escaped,input)

def identifier (fuel : Nat) (cs : List Char) := letters [] false (fuel+2) cs

theorem no_private_space (fuel : Nat) (rest : List Char) :
    identifier fuel (' ' :: rest) = none ∧ identifier fuel ('\n' :: rest) = none ∧
    identifier fuel ('\t' :: rest) = none := ⟨rfl,rfl,rfl⟩

theorem no_initial_joiner (fuel : Nat) (rest : List Char) :
    identifier fuel ('\\' :: 'u' :: '2' :: '0' :: '0' :: 'C' :: rest) = none ∧
    identifier fuel ('\\' :: 'u' :: '2' :: '0' :: '0' :: 'D' :: rest) = none :=
  ⟨rfl,rfl⟩

private def one (fuel : Nat) (line : Bool) (c : Char) (cs : List Char) :
    Option (Token × List Char) := do
  if c = '#' then
    let (name,_,rest) ← identifier fuel cs
    return (.hidden name line,rest)
  if c = '"' ∨ c = '\'' then
    let (s,rest) ← Text.quoted c cs
    return (.visible ⟨.text s,line⟩,rest)
  if digit c then
    if c = '0' then guard (!cs.head?.any digit)
    let (value,rest) := digits (c.toNat-48) cs
    guard (value ≤ 9007199254740991)
    guard (!rest.head?.any (fun x => idPart x || x == '.' || x == '\\' || x.toNat ≥ 128))
    return (.visible ⟨.natural value,line⟩,rest)
  if let some k := punctuation c then return (.visible ⟨k,line⟩,cs)
  let (name,escaped,rest) ← identifier fuel (c :: cs)
  return (.visible ⟨if escaped then .escaped name else .word name,line⟩,rest)
private def lineComment : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if Elements.lineEnd c then some (c :: cs)
    else if c.toNat < 128 then lineComment cs else none

private def scan (line : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok rev.reverse
  | 0, _ => reject "parser-limit" "generator token limit"
  | n+1, '/' :: '*' :: cs => do
    let some (changed,rest) := Elements.block cs | reject "unsupported-comment" "block"
    scan (line || changed) rev n rest
  | n+1, '/' :: '/' :: cs => do
    let some rest := lineComment cs | reject "unsupported-comment" "line"
    scan line rev n rest
  | n+1, c :: cs => do
    if whitespace c then scan (line || Elements.lineEnd c) rev n cs
    else
      let some (token,rest) := one n line c cs | reject "unsupported-token" "private generator"
      scan false (token :: rev) n rest

def lexAll (body : String) : Result Tokens := scan false [] body.utf8ByteSize (bytes body)


def visible : Tokens → Option Fields.Tokens
  | [] => some []
  | .hidden .. :: _ => none
  | .visible t :: ts => do return t :: (← visible ts)

theorem visible_only {tokens plain} (ok : visible tokens = some plain) :
    tokens = plain.map Token.visible := by
  induction tokens generalizing plain with
  | nil => cases ok; rfl
  | cons head rest ih =>
    cases head with
    | hidden => cases ok
    | visible t =>
      rw [visible] at ok
      obtain ⟨tail,next,ok⟩ := Fields.splitBind ok
      cases ok
      exact congrArg (List.cons (Token.visible t)) (ih next)
end JsProof.Test262.Classes.PrivateGenerator
