import Test262ReferenceAliasesString
import Test262NumeralLex

/-!
The extra punctuation is recognized ahead of Runtime.Lex and only at token boundaries. A line break after throw, spaced equality operators, replaced field names, ignored repeated initializers or trailing tokens all invalidate the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceAliases
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)

open ProtoRealm.Read (take)
abbrev Tokens := Runtime.Tokens

def readPart (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '!', '=' :: '=' :: rest => some (.symbol (.word "!=="),rest)
  | '=', '=' :: '=' :: _ => Runtime.Lex.read false line c cs
  | '=', '=' :: rest => some (.symbol (.word "=="),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan readPart (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported alias expression"

theorem scanned {s ts} (ok : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned readPart false (bytes s) ts := by
  unfold lex at ok
  split at ok
  · rename_i ran
    cases ok
    exact Numeral.Scanner.Stream.sound ran
  · cases ok

inductive Program where
  | mutate (x : Triple) (pushed : Text) (length : Nat) (y : Triple) (assigned expected : Text)
  | replace (x : Triple) (a b : Text)
  | append (suffix : Text)
  deriving Lean.ToExpr, DecidableEq

namespace Read

def literal : Tokens → Option (Text × Tokens)
  | ⟨.str x,_⟩::t => some (x,t)
  | _ => none

def diagnostic (suffix : List Runtime.Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.rp,.lc,.word "throw"] ts | none
  let (_,t) ← literal (← take [.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc,.semi] (← take suffix t)

def comparison (x y : String) (ts : Tokens) :=
  take [.word "if",.lp,.word x,.word "==",.word y] ts

def alias := take [.word "var",.word "itemsRef",.eq,.word "items",.semi]

def array := take [.word "items",.eq,.word "new",.word "Array",.lp]

def pair (ts : Tokens) : Option (Triple × Tokens) := do
  let (a,t) ← literal (← array (← take [.word "var"] ts))
  let (b,t) ← literal (← take [.comma] t)
  let (c,t) ← literal (← take [.comma] t)
  pure (⟨a,b,c⟩,← alias (← take [.rp,.semi] t))

def mutate (x : Triple) (ts : Tokens) : Option (Program × Tokens) := do
  let (v,t) ← literal (← take [.word "items",.dot,.word "push",.lp] ts)
  let t ← alias (← take [.rp,.semi] t)
  let ⟨.number n,_⟩::t ← take [.word "if",.lp,.word "itemsRef",.dot,.word "length",.word "!=="] t | none
  guard (n ≤ 8)
  let (y,t) ← pair (← diagnostic [] t)
  let (z,t) ← literal (← take [.word "items",.lb,.number 1,.rb,.eq] t)
  let (e,t) ← literal (← take [.semi,.word "if",.lp,.word "itemsRef",.lb,.number 1,.rb,.word "!=="] t)
  let t ← diagnostic [.plus,.lp,.word "itemsRef",.lb,.number 1,.rb,.rp] t
  pure (.mutate x v n y z e,t)

def replace (x : Triple) (ts : Tokens) : Option (Program × Tokens) := do
  let (a,t) ← literal (← array ts)
  let (b,t) ← literal (← take [.comma] t)
  let t ← comparison "items" "itemsRef" (← take [.rp,.semi] t)
  pure (.replace x a b,← diagnostic [] t)

def arrays (ts : Tokens) : Option (Program × Tokens) := do
  let (x,t) ← pair ts
  mutate x t <|> replace x t

def stringCase (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "item",.eq,.word "new",.word "String",.lp,.str StringCase.base,.rp,.semi] ts
  let t ← take [.word "var",.word "itemRef",.eq,.word "item",.semi] t
  let (suffix,t) ← literal (← take [.word "item",.addEq] t)
  let t ← comparison "item" "itemRef" (← take [.semi] t)
  pure (.append suffix,← diagnostic [] t)

def script (ts : Tokens) := arrays ts <|> stringCase ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,seen,ok⟩ := unpack ok
    cases t <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl

end JsProof.Test262.ReferenceAliases
