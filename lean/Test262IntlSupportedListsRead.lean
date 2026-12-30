import Test262IntlSupportedListsSyntax

/-!
Only primitive literals with no coercion hooks are admitted by the
negative-element reader. A string is accepted syntactically and then
must fail the independent exclusion check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedLists
open Values Objects


open PromiseMethod (take)
namespace Read
def element : Tokens → Option (Objects.Value × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | ⟨.word "NaN",_⟩::t => some (.primitive (.number .nan),t)
  | ⟨.word "true",_⟩::t => some (.primitive (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.primitive (.flag false),t)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.number n,_⟩::t => some (.primitive (.number (.ofNat n)),t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => some (.primitive (.number (Number.ofNat n).negate),t)
  | _ => none

def elems : Nat → Tokens → Option (List Objects.Value × Tokens)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← element t
    if let ⟨.rb,_⟩::rest := t then return ([v],rest)
    let (xs,t) ← elems n (← take [.comma] t)
    return (v::xs,t)

def elements (ts : Tokens) : Option Program := do
  let (xs,t) ← elems 16 (← take [.word "var",.word "notStringOrObject",.eq,.lb] ts)
  let t ← take ([.semi] ++ helper ++ [.word "notStringOrObject"] ++ each "value" ++
    raises "TypeError" ++ invoke "supported" [.lb,.word "value",.rb] ++ [.rc]) t
  let [] ← take (close ++ close) (← format t "value") | none
  return .elements xs
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "var",_⟩::_ := ts then return ← Read.elements ts
  let t ← take Read.helper ts
  match t with
  | ⟨.word "var",_⟩::_ => Read.omitted t
  | ⟨.lb,_⟩::_ => Read.matchers t
  | _ => Read.boxes t
end JsProof.Test262.IntlSupportedLists
