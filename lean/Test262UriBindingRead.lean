import Test262UriBindingProgram

/-!
§19.2.6. The built-in identifier, property, test operator, loop, helper and failure arms all belong to the same fully consumed Script. Strict inequality and throw line boundaries reuse NumericBinding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBinding
open JsProof.Values JsProof.Objects
open GeneratorMeta (World Store hidden fn key poisonCall unpack repack)


open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take)
open NumericBinding.Read (Terms Parser check fail message)

namespace Read

def named : Parser Native
  | ⟨.word "decodeURI",_⟩::ts => some (.decode,ts)
  | ⟨.word "decodeURIComponent",_⟩::ts => some (.decodePart,ts)
  | ⟨.word "encodeURI",_⟩::ts => some (.encode,ts)
  | ⟨.word "encodeURIComponent",_⟩::ts => some (.encodePart,ts)
  | _ => none

def literal (s : Text) : Option Native :=
  [Native.decode,.decodePart,.encode,.encodePart].find? (fun k => k.text == s)

def beginIf : Terms := [.word "if",.lp]
def member (k : Native) (prop : String) : Terms := [.word k.name,.dot,.word prop]

def enumeration (k : Native) (global : Bool) (ts : Tokens) : Option Program := do
  let receiver := if global then "this" else k.name
  let s := if global then k.text else length
  let get : Terms := [.word receiver,.dot,.word "propertyIsEnumerable",.lp,.str s,.rp]
  let ts ← check get "false" get ts
  let ts ← take [.word "var",.word "result",.eq,.word "true",.semi,
    .word "for",.lp,.word "var",.word "p",.word "in",.word receiver,.rp,.lc,
    .word "if",.lp,.word "p",.same,.str s,.rp,.lc,.word "result",.eq,.word "false",.semi,
    .rc,.rc] ts
  let [] ← check (beginIf ++ [.word "result"]) "true" [] ts | none
  return ⟨k,if global then .globalLoop else .lengthLoop⟩

def deletion (k : Native) (ts : Tokens) : Option Program := do
  let own := member k "hasOwnProperty" ++ [.lp,.str length,.rp]
  let get := member k "length"
  let ts ← check own "true" own ts
  let ts ← take ([.word "delete"] ++ get ++ [.semi]) ts
  let ts ← check (beginIf ++ own) "false" own ts
  let ts ← take (beginIf ++ get ++ [.same,.word "undefined",.rp,.lc]) ts
  let [] ← take [.rc] (← fail [] ts) | none
  return ⟨k,.deletion⟩

def readonly (ts : Tokens) : Option Program := do
  let (k,t) ← named (← take [.word "var",.word "x",.eq] ts)
  let t ← take [.dot,.word "length",.semi,.word "verifyNotWritable",.lp,.word k.name,.comma,
    .str length,.comma,.word "null",.comma,.word "Infinity",.rp,.semi] t
  let get := member k "length"
  let [] ← check (beginIf ++ get) "x" get t | none
  return ⟨k,.readonly⟩

def property (k : Native) (ts : Tokens) : Option Program := do
  if let some ts := take (member k "length" ++ [.bang,.number 1,.rp,.lc]) ts then
    let [] ← take [.rc] (← fail (member k "length") ts) | none
    return ⟨k,.arity⟩
  let ref := member k "prototype"
  let [] ← check ref "undefined" ref ts | none
  return ⟨k,.prototype⟩

def conditional (ts : Tokens) : Option Program := do
  if let some ts' := take [.word "this",.dot,.word "propertyIsEnumerable",.lp] ts then
    let (s,_) ← message ts'
    enumeration (← literal s) true ts
  else
    let (k,_) ← named ts
    property k ts <|> enumeration k false ts <|> deletion k ts

def caught (ts : Tokens) : Option Program := do
  let (k,ts) ← named (← take [.word "try",.lc,.word "new"] ts)
  let ts ← fail [.word "new",.word k.name,.lp,.rp] (← take [.lp,.rp,.semi] ts)
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp] ts
  let ts ← check [.lp,.word "e",.word "instanceof",.word "TypeError",.rp] "true" [.word "e"] ts
  let [] ← take [.rc] ts | none
  return ⟨k,.construction⟩

end Read

def lex := NumericBinding.lex

def parse (ts : Tokens) : Option Program := do
  if let some ts := take Read.beginIf ts then Read.conditional ts
  else Read.readonly ts <|> Read.caught ts

end JsProof.Test262.UriBinding
