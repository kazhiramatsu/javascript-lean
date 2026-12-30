import Test262StringReplaceConstructRun

/-! A direct Function call, with precisely zero source arguments
or one literal body accepted by the fixed host policy. Reject all
additional parameters, arbitrary source generation and shadowing.
The throw expression is parsed with the same body restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringReplaceConstruct
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted primitive)
open StringReplacePlain.Parser (subject)
open Values (Text)

abbrev lexAll := RegExpScan.lexAll

def pattern (t : Tokens) : Option (Pattern × Tokens) := do
  if let some (d,u) := primitive t then return (.value d,u)
  let .word name::u := t | none
  guard (safe name && name != "Function")
  return (.name name,u)

def function : Reader (Option Text)
  | .word "Function"::.lp::.rp::t => some (none,t)
  | .word "Function"::.lp::.text s::.rp::t => do
    guard (!s.isEmpty && permit ⟨[],s⟩ && (compile ⟨[],s⟩).isSome)
    return (some s,t)
  | _ => none

def invocation (ts : Tokens) :
    Option (StringReplacePlain.Subject × Pattern × Option Text × Tokens) := do
  let (s,.dot::.word "replace"::.lp::t) ← subject .none ts | none
  let (p,.comma::t) ← pattern t | none
  let (a,.rp::t) ← function t | none
  return (s,p,a,t)

def same : Pattern → Pattern → Bool
  | .value a,.value b => decide (a = b)
  | .name a,.name b => a == b
  | _,_ => false

def message (p : Pattern) (a : Option Text) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::t => do
    let (_,q,b,.rp::.semi::.rc::u) ← invocation t | none
    guard (same p q && decide (a = b))
    return u
  | _ => none

def ending : Pattern → Tokens → Bool
  | .name x,[.word "var",.word y,.semi] => x == y
  | .value _,[] => true
  | _,_ => false

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "if"::.lp::t := ts.map Lex.Token.kind | none
  let (s,p,a,.word "!=="::.text result::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::t) ← invocation t | none
  guard (ending p (← message p a t))
  return ⟨s,p,a,result⟩

end JsProof.Test262.StringReplaceConstruct
