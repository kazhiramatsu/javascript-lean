import ValueSource

/- ECMA-262, 16th edition, §§12.8 and 12.9.3.
   Preserve the M2 lexer. A decimal with a point or exponent occupies at
   least two ASCII bytes. Temporarily replace it by a space, one zero and
   enough spaces to keep the original byte width. An ordered, exact-position
   check then restores each literal. No caller supplies replacement data. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Lex
open Values

inductive Kind where
  | word (name : String)
  | decimal (magnitude : Nat)
  | fraction (coeff : Nat) (exp10 : Int)
  | bigint (magnitude : Int)
  | text (units : List Nat)
  | sign (negative : Bool)
  | dot | optional | comma | semi | question | colon
  | lp | rp | lb | rb | lc | rc
  | bang | gt
  | equal (strict negate : Bool)
  | logical (op : Logical)
  deriving Lean.ToExpr

structure Token where
  kind : Kind
  pos : Nat
  line : Bool
  deriving Lean.ToExpr

abbrev Tokens := List Token

def fromKind : Values.Source.Kind → Kind
  | .word s => .word s
  | .decimal n => .decimal n
  | .bigint n => .bigint n
  | .text s => .text s
  | .sign b => .sign b
  | .dot => .dot
  | .optional => .optional
  | .comma => .comma
  | .semi => .semi
  | .question => .question
  | .colon => .colon
  | .lp => .lp
  | .rp => .rp
  | .lb => .lb
  | .rb => .rb
  | .lc => .lc
  | .rc => .rc
  | .bang => .bang
  | .gt => .gt
  | .equal a b => .equal a b
  | .logical op => .logical op

def fromToken (t : Values.Source.Token) : Token := ⟨fromKind t.kind,t.pos,t.line⟩

structure Slot where
  pos : Nat
  coeff : Nat
  exp10 : Int

-- A token at pos+1 must be the exact zero which replaced this slot.
def Slot.emit (s : Slot) (line : Bool) : Token := ⟨.fraction s.coeff s.exp10,s.pos,line⟩

private structure Digits where
  value : Nat
  count : Nat
  rest : List Char

private def digits (v k : Nat) : List Char → Digits
  | [] => ⟨v,k,[]⟩
  | c :: cs =>
    if digit c then digits (v*10 + (c.toNat-48)) (k+1) cs
    else ⟨v,k,c :: cs⟩

private def bad (pos : Nat) (why : String) : Result α := reject "unsupported-literal" why pos

private def exponent (pos : Nat) (input : List Char) : Result (Int × Nat × List Char) := do
  match input with
  | 'e' :: cs | 'E' :: cs =>
    let (negative,count,after) := match cs with
      | '+' :: tail => (false,2,tail)
      | '-' :: tail => (true,2,tail)
      | _ => (false,1,cs)
    let ds := digits 0 0 after
    if ds.count = 0 then bad pos "missing digits in decimal exponent"
    let power := if negative then -(ds.value : Int) else (ds.value : Int)
    return (power,count+ds.count,ds.rest)
  | _ => return (0,0,input)

private def pointStarts : List Char → Bool
  | '.' :: c :: _ => digit c
  | _ => false

-- The initial sign is a unary token. A signed exponent is part of the
-- literal. The coefficient is accumulated directly in source order.
private def fraction (pos : Nat) (c : Char) (cs : List Char) :
    Result (Option (Slot × Nat × List Char)) := do
  if !digit c && !pointStarts (c :: cs) then return none
  let whole := digits 0 0 (c :: cs)
  let (point,tail) := match whole.rest with
    | '.' :: after => (1,digits whole.value 0 after)
    | rest => (0,⟨whole.value,0,rest⟩)
  let (e,count,rest) ← exponent pos tail.rest
  if point = 0 && count = 0 then return none
  if c = '0' && whole.count > 1 then bad pos "a decimal integer part cannot start with zero"
  if rest.head?.any idPart then bad pos "identifier after a decimal literal"
  if pointStarts rest then bad pos "two adjacent decimal literals"
  let width := whole.count + point + tail.count + count
  if width < 2 then bad pos "invalid decimal width"
  return some (⟨pos,tail.value,e - Int.ofNat tail.count⟩,width,rest)

-- This pass only locates possible numbers. M2 checks the complete spelling
-- of every unchanged token, including string escapes and BigInt suffixes.
private inductive Zone where
  | code | word | quoted (q : Char) | escape (q : Char)

private def Zone.check (c : Char) : Zone → Bool
  | .code => true
  | .word => !idPart c
  | _ => false

private def Zone.next (c : Char) : Zone → Zone
  | .escape q => .quoted q
  | .quoted q => if c = q then .code else if c = '\\' then .escape q else .quoted q
  | .code | .word =>
    if c = '\'' ∨ c = '"' then .quoted c else if idPart c then .word else .code

private def mask (pos : Nat) (zone : Zone) (rev : List Char) (slots : List Slot) :
    Nat → List Char → Result (String × List Slot)
  | _, [] => .ok (String.ofList rev.reverse, slots.reverse)
  | 0, _ => reject "parser-limit" "decimal scan limit" pos
  | n+1, c :: cs => do
    if zone.check c then
      if let some (slot,width,rest) ← fraction pos c cs then
        let padded := List.replicate (width - 2) ' ' ++ ('0' :: ' ' :: rev)
        return ← mask (pos+width) .code padded (slot::slots) n rest
    mask (pos+c.utf8Size) (zone.next c) (c::rev) slots n cs

-- String.toList depends on choice in this Lean release. Reconstruct
-- the scalar sequence from bytes and check its complete UTF-8 encoding
-- before allowing any numeric rewrite. The ASCII path has no decoding.
private def scalarBytes : List Char → List Char
  | [] => []
  | c :: cs =>
    if c.toNat < 128 then c :: scalarBytes cs else
    if c.toNat < 224 then
      match cs with
      | d :: rest =>
        Char.ofNat (c.toNat%32*64 + d.toNat%64) :: scalarBytes rest
      | _ => []
    else if c.toNat < 240 then
      match cs with
      | d :: e :: rest =>
        Char.ofNat ((c.toNat%16*64 + d.toNat%64)*64 + e.toNat%64) :: scalarBytes rest
      | _ => []
    else
      match cs with
      | d :: e :: f :: rest =>
        Char.ofNat (((c.toNat%8*64 + d.toNat%64)*64 + e.toNat%64)*64 + f.toNat%64)
          :: scalarBytes rest
      | _ => []

def prepare (s : String) : Result (String × List Slot) := do
  let raw := bytes s
  if raw.all (fun c => c.toNat < 128) then return ← mask 0 .code [] [] s.utf8ByteSize raw
  let chars := scalarBytes raw
  if bytes (String.ofList chars) ≠ raw then
    reject "unsupported-token" "invalid UTF-8 before scanning decimals"
  mask 0 .code [] [] s.utf8ByteSize chars

def restore (slots : List Slot) : Values.Source.Tokens → Result Tokens
  | [] => match slots with
    | [] => .ok []
    | s :: _ => bad s.pos "missing decimal position"
  | t :: ts => do
    match slots with
    | [] => return fromToken t :: ts.map fromToken
    | s :: ss =>
      if t.pos < s.pos then return fromToken t :: (← restore slots ts)
      if t.pos = s.pos+1 then
        let .decimal 0 := t.kind | bad s.pos "unexpected decimal token"
        return s.emit t.line :: (← restore ss ts)
      else bad s.pos "misplaced decimal position"

def lexAll (s : String) : Result Tokens := do
  let (input,slots) ← prepare s
  let ts ← Values.Source.lexAll input
  restore slots ts

end JsProof.Test262.Lex
