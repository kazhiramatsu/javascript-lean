import Test262StringUnitsLoop
import Test262LengthOperandLex
import Test262RelationOrderRead

/-!
Use the 16th-edition strict literal reader, including UTF-8 decoding and UTF-16 conversion. Hexadecimal integer tokens, strict inequality and the inclusive upper bound must be contiguous. The loop preserves the order of the two indexed operands. No line break may separate the counter from postfix ++ or the throw from its expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnits
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Heap Object Descriptor)
open Objects.Strings.Series (fromCode single addition Sum Singleton)
open AnnexProperty (allowed permit)

open ComputedReserved.Read (take)
open RelationOrder.Read (string word noLine notEqual)

abbrev Tokens := RelationOrder.Tokens

/-- Both multi-byte punctuation tokens are scanned without trivia.
The internal tag "<=" cannot be an IdentifierName. -/
def scan : Nat → Bool → Runtime.Input → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,_,'!'::'='::'='::cs => do pure (.notEqual::(← scan n false cs))
  | n+1,line,'<'::'='::cs => do
    pure (.standard ⟨.word "<=",line⟩::(← scan n false cs))
  | n+1,line,'0'::'x'::cs | n+1,line,'0'::'X'::cs => do
    let (value,digits,t) := LengthOperand.readHex 0 0 cs
    guard (digits > 0 && value < 65536 && !t.head?.any (fun c => idPart c || c == '\\'))
    pure (.standard ⟨.number value,line⟩::(← scan n false t))
  | n+1,line,c::cs => do
    let (part,t) ← Runtime.Lex.read false line c cs
    let tail ← scan n part.after t
    match part with
    | .space _ => pure tail
    | .symbol sym => pure (.standard ⟨sym,line⟩::tail)

def lex (s : String) : Result Tokens :=
  match scan s.utf8ByteSize true (bytes s) with
  | none => reject "syntax" "unsupported string unit token"
  | some ts => .ok ts

inductive Program where
  | sequence (qs : List Question)
  | loop (p : Table)
  deriving Lean.ToExpr

namespace Read

def nat : Tokens → Option (Nat × Tokens)
  | .standard ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def input : Tokens → Option (Input × Tokens)
  | .standard ⟨.str s,_⟩::t => some (.text s,t)
  | .standard ⟨.number n,_⟩::t => some (.code n,t)
  | _ => none

def callee := take [.word "String",.dot,.word "fromCharCode",.lp]

def expr : Tokens → Option (Expr × Tokens)
  | .standard ⟨.str s,_⟩::t => some (.literal s,t)
  | ts => do
    let (x,t) ← input (← callee ts)
    let t ← take [.rp] t
    match t with
    | .standard ⟨.plus,_⟩::t =>
      let (suffix,t) ← string t
      pure (.apply x (some suffix),t)
    | t => pure (.apply x none,t)

def diagnostic (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "throw"] ts
  noLine t
  take [.word "new",.word "Test262Error",.lp] t

def question (ts : Tokens) : Option (Question × Tokens) := do
  let (a,t) ← expr (← take [.word "if",.lp] ts)
  let (b,t) ← expr (← notEqual t)
  let (message,t) ← string (← diagnostic t)
  pure (⟨a,b,message⟩,← take [.rp,.semi,.rc] t)

def questions : Nat → Tokens → Option (List Question)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← question t
    pure (q :: (← questions n t))

def column : String → Option Column
  | "unicode" => some .unicode
  | "hex" => some .hex
  | "CharacterCode" => some .code
  | _ => none

def array {α : Type} (cell : Tokens → Option (α × Tokens)) :
    Nat → Tokens → Option (List α × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← cell t
    match t with
    | .standard ⟨.rb,_⟩::t => pure ([x],t)
    | .standard ⟨.comma,_⟩::t =>
      let (xs,t) ← array cell n t
      pure (x::xs,t)
    | _ => none

def index (k : String) := take [.word k,.lb,.word "index",.rb]

def left (c : Column) (ts : Tokens) : Option Tokens := do
  if c.convert then
    take [.rp] (← index c.left (← callee ts))
  else index c.left ts

def body (c : Column) (ts : Tokens) : Option Tokens := do
  let t ← left c (← take [.word "if",.lp] ts)
  let t ← index c.right (← notEqual t)
  let t ← take [.str (ascii "#"),.plus] (← diagnostic t)
  take [.plus,.str (ascii " "),.rp,.semi,.rc,.rc] (← index c.right t)

def loop (ts : Tokens) : Option Table := do
  let (name,t) ← word ts
  let c ← column name
  let (xs,t) ← array input 128 (← take [.eq,.lb] t)
  let (ys,t) ← array string 128 (← take [.semi,.word "var",.word c.right,.eq,.lb] t)
  let t ← take [.semi,.word "for",.lp,.word "var",.word "index",.eq,.number 0,
    .semi,.word "index",.word "<="] t
  let (last,t) ← nat t
  let t ← take [.semi,.word "index"] t
  noLine t
  let [] ← body c (← take [.increment,.rp,.lc] t) | none
  pure ⟨c,xs,ys,last⟩

end Read

def parse : Tokens → Option Program
  | .standard ⟨.word "var",_⟩::t => (Read.loop t).map Program.loop
  | t => (Read.questions 32 t).map Program.sequence

end JsProof.Test262.StringUnits
