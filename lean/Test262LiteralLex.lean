import ValueSource

/-! One-pass lexer for the closed nested-literal scripts. Work on ASCII
bytes and count positions while consuming the token, avoiding repeated
length traversals over long diagnostic strings and following statements.
This fragment admits unescaped quotes and line comments. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.LiteralScripts
open Values

private def quoted (quote : Char) (pos : Nat) (rev : Text) :
    List Char → Option (Text × Nat × List Char)
  | [] => none
  | c :: cs =>
    if c = quote then some (rev.reverse,pos+1,cs)
    else if c = '\\' ∨ c = '\r' ∨ c = '\n' then none
    else quoted quote (pos+1) (c.toNat :: rev) cs

private def word (pos : Nat) (rev : List Char) : List Char → String × Nat × List Char
  | [] => (String.ofList rev.reverse,pos,[])
  | c :: cs =>
    if idPart c then word (pos+1) (c :: rev) cs
    else (String.ofList rev.reverse,pos,c :: cs)

private def digits (pos value : Nat) : List Char → Option (Nat × Nat × List Char)
  | [] => some (value,pos,[])
  | c :: cs =>
    if digit c then
      if value = 0 then none else digits (pos+1) (value * 10 + (c.toNat-48)) cs
    else if idPart c then none
    else some (value,pos,c :: cs)

private def afterComment (pos : Nat) : List Char → Nat × List Char
  | [] => (pos,[])
  | c :: cs =>
    if c = '\r' ∨ c = '\n' then (pos+1,cs) else afterComment (pos+1) cs

private def single : Char → Option Source.Kind
  | '=' => some .gt
  | '+' => some (.sign false)
  | '-' => some (.sign true)
  | '(' => some .lp
  | ')' => some .rp
  | '{' => some .lc
  | '}' => some .rc
  | '[' => some .lb
  | ']' => some .rb
  | ',' => some .comma
  | ':' => some .colon
  | ';' => some .semi
  | '.' => some .dot
  | _ => none

private def tokenize (pos : Nat) (line : Bool) (acc : Source.Tokens) :
    Nat → List Char → Result Source.Tokens
  | _, [] => .ok acc.reverse
  | 0, _ => reject "syntax" "byte budget exhausted"
  | n+1, '/' :: '/' :: cs =>
    let (next,tail) := afterComment (pos+2) cs
    tokenize next true acc n tail
  | n+1, '!' :: '=' :: '=' :: cs =>
    tokenize (pos+3) false (⟨.equal true true,pos,line⟩ :: acc) n cs
  | n+1, c :: cs => do
    if whitespace c then return ← tokenize (pos+1) (line || c == '\r' || c == '\n') acc n cs
    if c = '\'' ∨ c = '"' then
      let some (units,next,tail) := quoted c (pos+1) [] cs | reject "syntax" "invalid quote"
      return ← tokenize next false (⟨.text units,pos,line⟩ :: acc) n tail
    if digit c then
      let some (v,next,tail) := digits (pos+1) (c.toNat-48) cs | reject "syntax" "invalid integer"
      return ← tokenize next false (⟨.decimal v,pos,line⟩ :: acc) n tail
    if idStart c then
      let (name,next,tail) := word (pos+1) [c] cs
      return ← tokenize next false (⟨.word name,pos,line⟩ :: acc) n tail
    let some k := single c | reject "syntax" "unrecognized token"
    tokenize (pos+1) false (⟨k,pos,line⟩ :: acc) n cs

private def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _
  | ⟨.decimal _,_,_⟩ :: ⟨.dot,_,_⟩ :: _
  | ⟨.sign _,_,_⟩ :: ⟨.sign _,_,_⟩ :: _ => false
  | _ :: tail => boundaries tail

def lexAll (s : String) : Result Source.Tokens := do
  let cs := bytes s
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII input"
  let ts ← tokenize 0 false [] s.utf8ByteSize cs
  if !boundaries ts then reject "syntax" "invalid adjacent tokens"
  return ts

end JsProof.Test262.LiteralScripts
