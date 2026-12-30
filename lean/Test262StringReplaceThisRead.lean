import Test262StringReplaceThisSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (literal restricted safe)
open Values (Text)

def binding (name : String) : Tokens → Option (Option String × Tokens)
  | .word "var"::.word result::.gt::t =>
    if safe result && name != result then some (some result,t) else none
  | ts => some (none,ts)

def assertion (name : String) : Tokens → Option Result
  | .word "assert"::.dot::.word "sameValue"::.lp::.word id::.comma::.text value::xs => do
    guard (id = name)
    match xs with
    | [.rp,.semi] | [.comma,.text _,.rp,.semi] => return ⟨name,value⟩
    | _ => none
  | _ => none

def finish : Option String → Branch → Tokens → Option (Option Result)
  | some result,_,ts => (assertion result ts).map some
  | none,.requireUndefined _,[] => some none
  | _,_,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "var"::.word name::.gt::.word "this"::.semi::t := ts.map Lex.Token.kind | none
  guard (safe name)
  let (result,.text subject::.dot::.word "replace"::.lp::.word pattern::.comma::
    .word "function"::.lp::.rp::.lc::t) ← binding name t | none
  let pat ← literal pattern
  let (body,.rc::.rp::.semi::xs) ← code name t | none
  return ⟨name,← finish result body.branch xs,subject,pat,body⟩

end JsProof.Test262.StringReplaceThis
