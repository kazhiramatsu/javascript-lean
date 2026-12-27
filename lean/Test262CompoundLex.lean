import Test262CompoundArithmetic
import Test262GlobalNames

/-!
Scan the assignment punctuators directly from contiguous source bytes.
A comment or line break cannot splice half an operator into another.
Keep line terminators for the restricted productions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)
abbrev Tokens := Runtime.Tokens
namespace Scanner
def punctuator : List Char → Option (String × List Char)
  | '>'::'>'::'>'::'='::rest => some (">>>=",rest)
  | '*'::'*'::'='::rest => some ("**=",rest)
  | '<'::'<'::'='::rest => some ("<<=",rest)
  | '>'::'>'::'='::rest => some (">>=",rest)
  | '&'::'&'::'='::rest => some ("&&=",rest)
  | '|'::'|'::'='::rest => some ("||=",rest)
  | '?'::'?'::'='::rest => some ("??=",rest)
  | '!'::'='::'='::rest => some ("!==",rest)
  | '*'::'='::rest => some ("*=",rest)
  | '/'::'='::rest => some ("/=",rest)
  | '%'::'='::rest => some ("%=",rest)
  | '+'::'='::rest => some ("+=",rest)
  | '-'::'='::rest => some ("-=",rest)
  | '&'::'='::rest => some ("&=",rest)
  | '^'::'='::rest => some ("^=",rest)
  | '|'::'='::rest => some ("|=",rest)
  | _ => none

/-- Read the remaining digits without rounding a Number literal. The budget
    bounds reduction. Only values with at most 53 significant bits enter
    the exact fragment. An out-of-radix digit cannot terminate the token. -/
def magnitude (base budget value : Nat) : List Char → Option (Nat × List Char)
  | [] => some (value,[])
  | c::cs => do
    match NumericText.digit base c.toNat with
    | some d =>
      guard (0 < budget)
      magnitude base (budget - 1) (base * value + d) cs
    | none =>
      guard (!idPart c)
      return (value,c::cs)

def prefixed (base : Nat) (cs : List Char) : Option (List Runtime.Lexeme × List Char) := do
  let c :: rest := cs | none
  let d ← NumericText.digit base c.toNat
  let (n,tail) ← magnitude base 52 d rest
  guard (n < 9007199254740992)
  return ([.number n],tail)

def numeric (c : Char) (cs : List Char) : Option (List Runtime.Lexeme × List Char) :=
  match c, cs with
  | '0', 'b'::tail | '0', 'B'::tail => prefixed 2 tail
  | '0', 'o'::tail | '0', 'O'::tail => prefixed 8 tail
  | '0', 'x'::tail | '0', 'X'::tail => prefixed 16 tail
  | _, _ => ObjectBox.Scanner.numeric c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (tokens,tail) ← numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan fuel false tail)
    if let some (symbol,tail) := punctuator (c::cs) then
      return ⟨.word symbol,line⟩ :: (← scan fuel false tail)
    if c.toNat == 194 then
      let d::rest := cs | none
      guard (d.toNat == 160)
      return ← scan fuel line rest
    if c == '#' then
      guard (cs.head?.any idStart)
      return ⟨.word "#",line⟩ :: (← scan fuel false cs)
    let (part,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel part.after tail
    return part.emit line more
end Scanner

def lexAll (s : String) : Result Tokens :=
  match Scanner.scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported compound assignment"
  | some ts => .ok ts

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def binding (t : Tokens) : Option (String × Tokens) := do
  let (s,t) ← word t
  guard (Realm.scriptIdentifier s)
  return (s,t)

def operator : Reader Operator
  | ⟨.word "**=",_⟩::t => some (.binary .exp,t)
  | ⟨.word "*=",_⟩::t => some (.binary .mul,t)
  | ⟨.word "/=",_⟩::t => some (.binary .div,t)
  | ⟨.word "%=",_⟩::t => some (.binary .mod,t)
  | ⟨.word "+=",_⟩::t => some (.binary .add,t)
  | ⟨.word "-=",_⟩::t => some (.binary .sub,t)
  | ⟨.word "<<=",_⟩::t => some (.binary .shl,t)
  | ⟨.word ">>>=",_⟩::t => some (.binary .ushr,t)
  | ⟨.word ">>=",_⟩::t => some (.binary .shr,t)
  | ⟨.word "&=",_⟩::t => some (.binary .band,t)
  | ⟨.word "^=",_⟩::t => some (.binary .bxor,t)
  | ⟨.word "|=",_⟩::t => some (.binary .bor,t)
  | ⟨.word "&&=",_⟩::t => some (.and,t)
  | ⟨.word "||=",_⟩::t => some (.or,t)
  | ⟨.word "??=",_⟩::t => some (.nullish,t)
  | _ => none

theorem binding_local {t rest : Tokens} {s : String}
    (ok : binding t = some (s,rest)) : Realm.scriptNames.contains s = false := by
  rw [binding] at ok
  obtain ⟨⟨a,_⟩,_,rest⟩ := unpack ok
  obtain ⟨_,safe,done⟩ := unpack rest
  cases done
  exact Realm.not_global (guarded safe)

end Read
end JsProof.Test262.Compound
