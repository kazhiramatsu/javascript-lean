import Test262ShadowWrapRead

/-!
The caller's array contains strings spelling inner expressions. Parse the
hole in its own grammar and keep zero, the BigInt and the four constructor or
literal spellings distinct from the outer String values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted)

def outerValue : Material → Lexeme
  | .zero => .number 0
  | .null => .word "null"
  | .undef => .word "undefined"
  | .nan => .word "NaN"
  | .infinity => .word "Infinity"
  | .flag => .word "false"
  | m => .str m.spell

def stringified : Lexeme → Option Text
  | .str s => some s
  | .number 0 => some (ascii "0")
  | .word "null" => some (ascii "null")
  | .word "undefined" => some (ascii "undefined")
  | .word "false" => some (ascii "false")
  | .word "NaN" => some (ascii "NaN")
  | .word "Infinity" => some (ascii "Infinity")
  | _ => none

def inserted (s : Text) : Option Material :=
  if s = ascii "null" then some .null
  else if s = ascii "undefined" then some .undef
  else if s = ascii "0" then some .zero
  else if s = ascii "1n" then some .bigint
  else if s = ascii "false" then some .flag
  else if s = ascii "NaN" then some .nan
  else if s = ascii "Infinity" then some .infinity
  else if s = ascii "Symbol()" then some .symbol
  else if s = ascii "[]" then some .array
  else if s = ascii "{}" then some .object
  else none

theorem splice (m : Material) :
    stringified (outerValue m) = some m.spell ∧ inserted m.spell = some m ∧
      (∀ s, m.realize ≠ .primitive (.text s)) ∧ title m.realize = str "" := by
  refine ⟨?_,?_,not_text m,no_conversion m⟩ <;> cases m <;> rfl

def entries : List Material → List Lexeme
  | [] => []
  | m::ms => outerValue m :: (if ms.isEmpty then [] else .comma :: entries ms)

def loopHeader : List Lexeme :=
  [.word "for",.lp,.word "const",.word "name",.word "of",.lb] ++ entries materials ++
  [.rb,.rp,.lc,.word "wrapped",.eq,.word "r",.dot,.word "evaluate",.lp]

/-- The cooked prefix ends in the descriptor's colon, optionally followed by
space. Neither fragment may start a comment. The comma after the expression
prevents token fusion, even for 1n and parenthesis-delimited Symbol(). -/
def layout (pre post : Text) : Option Unit := do
  guard (!pre.any (fun u => u == 47) && !post.any (fun u => u == 47))
  let [] ← take (decl ++ [.word "Object",.dot,.word "defineProperty",.lp,.word "fn",.comma,
    .str (ascii "name"),.comma,.lc,.word "value",.colon]) (← decode pre) | none
  done (← take attributes (← decode post))

def request (ts : Tokens) : Option (Request × Tokens) := do
  let (k,t) ← readKey (← take [.word "verifyProperty",.lp,.word "wrapped",.comma] ts)
  let (v,t) ← readValue (← take [.comma,.lc,.word "value",.colon] t)
  let t ← take [.comma,.word "enumerable",.colon,.word "false",.comma,
    .word "writable",.colon,.word "false",.comma,.word "configurable",.colon,
    .word "true",.comma,.rc,.rp,.semi] t
  return (⟨k,v⟩,t)

def fill (q : Request) (m : Material) : Option Claim := do
  let value ← inserted (← stringified (outerValue m))
  return .check (.rename value) q

theorem fill_exact (q : Request) (m : Material) :
    fill q m = some (.check (.rename m) q) := by
  rw [fill,(splice m).1];dsimp only [Option.bind_eq_bind, Option.bind]
  rw [(splice m).2.1];rfl

def series (ts : Tokens) : Option (List Claim) := do
  let ((pre,.hole),t) ← TemplateValues.Read.segment true (← take loopHeader ts) | none
  let t ← take [.word "String",.lp,.word "name",.rp] t
  let ((post,.final),t) ← TemplateValues.Read.segment false t | none
  layout (← pre.cooked) (← post.cooked)
  let (q,t) ← request (← take [.rp,.semi] t)
  let [] ← take [.rc] t | none
  materials.mapM (fill q)

end JsProof.Test262.ShadowWrap
