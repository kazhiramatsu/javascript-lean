import Test262StringReplaceGlobalRun

/-! Require four different Script names in the constructor form.
Inspect every diagnostic expression as well as the comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
namespace JsProof.Test262.StringReplaceGlobal
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text Datum)

abbrev lexAll := RegExpScan.lexAll

structure Names where
  regexp : String
  variableName : String
  subject : String
  replacement : String

def Names.valid (n : Names) :=
  safe n.regexp && safe n.variableName && safe n.subject && safe n.replacement &&
  n.regexp != n.variableName && n.regexp != n.subject && n.regexp != n.replacement &&
  n.variableName != n.subject && n.variableName != n.replacement && n.subject != n.replacement

def declarations : Tokens → Option (Names × Text × Text × Tokens)
  | .word "var"::.word pat::.gt::.word "new"::.word "RegExp"::.lp::.word id::.comma::
      .text [103]::.rp::.semi::.word "var"::.word name::.gt::.word "String"::.lp::.text s::
      .rp::.semi::.word "var"::.word sub::.gt::.text x::.semi::t => do
    let env := Names.mk pat id name sub
    guard (env.valid && StringPattern.charRange s && s.length ≤ 128)
    return (env,s,x,t)
  | _ => none

def variableCall (env : Names) : Tokens → Option Tokens
  | .word x::.dot::.word "replace"::.lp::.word y::.comma::.word z::.rp::t => do
    guard (x = env.subject ∧ y = env.regexp ∧ z = env.replacement)
    return t
  | _ => none

def inlineCall (obj : String) : Reader (RegExpSyntax.Literal × Datum)
  | .word "String"::.lp::.word x::.rp::.dot::.word "replace"::.lp::.word raw::.comma::t => do
    guard (x = obj)
    let pat ← RegExpSyntax.literal raw
    guard (pat.flags = [103])
    let (d,.rp::t) ← StringReplacePlain.Parser.value t | none
    return ((pat,d),t)
  | _ => none

def message (more : Tokens → Option Tokens) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::t => do
    let .rp::.semi::.rc::u ← more t | none
    return u
  | _ => none

def assertion (more : Tokens → Option Tokens) : Reader Text
  | .word "!=="::.text expected::.rp::.lc::.word "throw"::.word "new"::
      .word "Test262Error"::.lp::.text _::t => do
    return (expected,← message more t)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let t := ts.map Lex.Token.kind
  if let some (env,s,r,.word "if"::.lp::u) := declarations t then
    let (v,[.word "var",.word name,.semi]) ←
      assertion (variableCall env) (← variableCall env u) | none
    guard (name = env.variableName)
    return ⟨.stored name s,.text r,v⟩
  let (some localObj,.word "if"::.lp::u) ← StringPatternPair.Parser.init t | none
  let ((pat,r),u) ← inlineCall localObj.id u
  let (v,[]) ← assertion (fun xs => (inlineCall localObj.id xs).map Prod.snd) u | none
  return ⟨.literal localObj.method pat,r,v⟩

end JsProof.Test262.StringReplaceGlobal
