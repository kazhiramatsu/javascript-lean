import Test262AsyncLinesRun
import Test262NumeralLex
import Test262AsyncFromSyncSyntax

/-!
Preserve the escape spelling and exact line boundary before the second token. The binding identifier cannot be followed by a line break before the arrow. A line break after the function keyword is allowed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLines
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)

open JsProof.Test262.Runtime (Lexeme Tokens Input)
open AsyncFromSync (take start tight)

-- The escape spelling is a distinct identifier token. It cannot be used
-- for the contextual keyword initiating an async function or arrow.
def escaped := "\\u0061sync"

def read (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '\\','u'::'0'::'0'::'6'::'1'::'s'::'y'::'n'::'c'::t => do
    guard (!t.head?.any (fun ch => idPart ch || ch == '\\'))
    pure (.symbol (.word escaped),t)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : JsProof.Result Tokens :=
  match Numeral.Scanner.Stream.scan read (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "async-lines" "unsupported identifier token"

theorem scanned (h : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned read false (bytes s) ts := by
  unfold lex at h
  split at h
  next seen => cases h; exact Numeral.Scanner.Stream.sound seen
  next => cases h

namespace Read
def routine := take [.word "function",.word "foo",.lp,.rp,.lc,.rc]

def following : Tokens → Option (Bool × Tail × Tokens)
  | ⟨.word "function",line⟩::t => do
    pure (line,.declaration,← routine (⟨.word "function",line⟩::t))
  | ⟨.word arg,line⟩::t => do
    guard (identifier arg)
    pure (line,.arrow,← take [.arrow,.lc,.rc] (← tight t))
  | _ => none

def assertion (ts : Tokens) : Option Program := do
  let ⟨.word spelling,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",
    .comma,.word "function",.lp,.rp,.lc] ts | none
  guard (spelling == "async" || spelling == escaped)
  let (line,tail,t) ← following t
  let [] ← take [.rc,.rp,.semi] t | none
  if line then pure (.split (spelling == escaped) tail)
  else do
    guard (spelling == "async")
    pure (.joined tail)

def property (ts : Tokens) : Option Program := do
  let t ← routine (← start "async" (← take [.lp] ts))
  let [] ← take [.dot,.word "prototype",.rp] t | none
  pure .expression

def declaration (ts : Tokens) : Option Program := do
  let t ← routine (← start "async" ts)
  let [] ← take [.word "assert",.lp,.word "foo",.word "instanceof",.word "Function",.rp,.semi] t | none
  pure .declaration

def intrinsic (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "AsyncFunction",.eq,.word "getWellKnownIntrinsicObject",.lp,
    .str (ascii "%AsyncFunction%"),.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",.lp] ts
  let t ← take [.lp,.rp] (← start "async" t)
  let [] ← take [.arrow,.lc,.rc,.rp,.comma,.word "AsyncFunction",.dot,.word "prototype",.rp,.semi]
    (← tight t) | none
  pure .intrinsic

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "assert",_⟩::_ => Read.assertion ts
  | ⟨.word "async",_⟩::_ => Read.declaration ts
  | ⟨.lp,_⟩::_ => Read.property ts
  | ⟨.word "var",_⟩::_ => Read.intrinsic ts
  | _ => none

end JsProof.Test262.AsyncLines
