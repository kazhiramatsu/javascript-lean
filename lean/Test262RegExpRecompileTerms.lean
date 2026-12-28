import Test262RegExpRecompileRun
import Test262RegExpCursorRead

/-! Admit a regexp literal only if construction is supported.
An explicit compile error assertion requires a positive error reason.
A parser failure alone does not justify the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpRecompile.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpSetSite (Literal)
open BigIntMethod.Parser (close blockEnd)

def legal (name : String) := Realm.scriptIdentifier name &&
  !["undefined","assert","SyntaxError","TypeError","arguments","eval"].contains name

def literal (word : String) : Option Literal := do
  let x ← RegExpModifier.spelling word
  guard (derive x.pattern x.code).isSome
  return ⟨x.pattern,x.code⟩

def flags : Reader (Option Text)
  | .rp :: xs | .comma :: .word "undefined" :: .rp :: xs => some (none,xs)
  | .comma :: .text f :: .rp :: xs => some (some f,xs)
  | _ => none

def constructor : Reader Literal
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: xs => do
    let (f,tail) ← flags xs
    guard (derive s (f.getD [])).isSome
    return (⟨s,f.getD []⟩,tail)
  | _ => none

def pattern (name : String) : Reader Pattern
  | .word "undefined" :: xs => some (.absent,xs)
  | .word k :: xs => do
    if name = k then return (.self,xs)
    return (.literal (← literal k),xs)
  | .text s :: xs => some (.text s,xs)
  | _ => none

def parameters (name : String) : Reader (Pattern × Option Text)
  | .rp :: xs => some ((.absent,none),xs)
  | ts => do
    let (p,rest) ← pattern name ts
    let (f,tail) ← flags rest
    return ((p,f),tail)

def call (name : String) (goal : Expect) : Reader Command
  | .word k :: .dot :: .word "compile" :: .lp :: ts => do
    guard (name = k)
    let ((p,f),tail) ← parameters name ts
    return (.invoke p f goal,tail)
  | _ => none

def thrown (name : String) : Reader Command
  | .word err :: .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let goal ← match err with
      | "SyntaxError" => some Expect.syntaxError
      | "TypeError" => some Expect.typeError
      | _ => none
    let (c,rest) ← call name goal xs
    return (c,← close none (← blockEnd rest))
  | _ => none

def exposure : Reader Projection
  | .word "source" :: xs => some (.source,xs)
  | .word "flags" :: xs => some (.flags,xs)
  | .word "toString" :: .lp :: .rp :: xs => some (.display,xs)
  | _ => none

private def same : Projection → Projection → Bool
  | .source,.source | .flags,.flags | .display,.display => true
  | _,_ => false

def query : Reader Action
  | .word "test" :: .lp :: .text s :: .rp :: .comma :: .word b :: xs => do
    guard (b = "true" ∨ b = "false")
    return (.inspect (.test s (decide (b = "true"))),← close none xs)
  | .word "lastIndex" :: .comma :: .decimal n :: xs => do
    guard (n ≤ 2^53)
    return (.inspect (.index n),← close none xs)
  | ts => do
    let (k,.comma :: rest) ← exposure ts | none
    let (x,.dot :: more) ← constructor rest | none
    let (right,tail) ← exposure more
    guard (same k right)
    return (.compare k x,← close none tail)

end JsProof.Test262.RegExpRecompile.Parser
