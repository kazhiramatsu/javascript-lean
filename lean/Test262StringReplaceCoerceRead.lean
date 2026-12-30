import Test262StringReplaceCoerceSyntax

/-! The initialized comparison and the first throw are bypassed
on abrupt completion. Require an exact TypeError instanceof check
with the catch binding and no shadowing of either constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (literal restricted safe)
open StringRoundMV.Parser (unsigned)

def argument (env : FrameSyntax) (ts : Tokens) : Option (Plan × Tokens) := do
  if let some id := env.item then
    let .word x::t := ts | none
    guard (id = x)
    return (.replacement env.pat,t)
  let (n,t) ← unsigned false ts
  return (.search env.pat n,t)

def condition (id : String) : Tokens → Option (Bool × Tokens)
  | .bang::.lp::.word name::.word "instanceof"::.word "TypeError"::.rp::.rp::.lc::t =>
    if id == name then some (true,t) else none
  | .word name::.word "instanceof"::.word "TypeError"::.rp::.lc::t =>
    if id == name then some (false,t) else none
  | _ => none

def caught (ts : Tokens) : Option (String × Bool) := do
  let .word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.rp::.semi::.rc::
    .word "catch"::.lp::.word id::.rp::.lc::.word "if"::.lp::t := ts | none
  let (expected,.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::u) ←
    condition id t | none
  match u with
  | [.rp,.semi,.rc,.rc] => return (id,expected)
  | [.sign false,.word ref,.rp,.semi,.rc,.rc] =>
    guard (id = ref)
    return (id,expected)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts && lineBeforeTry ts)
  let (env,.word "try"::.lc::.word "var"::.word result::.gt::.word self::.dot::
    .word "replace"::.lp::.word id::.comma::t) ← setup (ts.map Lex.Token.kind) | none
  guard (env.self == self && env.search == id)
  let (plan,.rp::.equal true false::.text _::.semi::t) ← argument env t | none
  let (err,expected) ← caught t
  guard (distinct ([self,id,result,err] ++ env.item.toList))
  return ⟨env.input,plan,expected⟩

end JsProof.Test262.StringReplaceCoerce
