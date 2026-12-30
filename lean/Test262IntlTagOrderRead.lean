import Test262IntlTagOrderProgram

/-!
Only data-property literal tables, a finite Object.entries iteration and
an optional negative loop with a non-line-terminated arrow are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagOrder
open Values Objects


namespace Read
open PromiseMethod (take)

def literal : Nat → Tokens → Option (Rows × Tokens)
  | 0,t => do return ([],← take [.rc,.semi] t)
  | n+1,⟨.str s,_⟩::⟨.colon,_⟩::⟨.str y,_⟩::⟨.comma,_⟩::t => do
    let (xs,t) ← literal n t
    return ((s,y)::xs,t)
  | _,_ => none

def assertion (v : String) : Words :=
  let message := template ("new Intl.Locale(\"${" ++ v ++ "}\").toString() returns \"${canonical}\"")
  same ++ construct ++ [.word v,.rp,.dot,.word "toString",.lp,.rp,.comma,
    .word "canonical",.comma,message,.rp,.semi]

def negative (ts : Tokens) : Option (List Text) := do
  let t ← take [.word "const",.word "invalidLanguageTags",.eq,.lb] ts
  let (bad,t) ← IntlKeyword.Read.strings 7 t
  let ⟨.arrow,false⟩::t ← take [.semi,.word "for",.lp,.word "const",.word "langtag",
    .word "of",.word "invalidLanguageTags",.rp,.lc,.word "assert",.dot,.word "throws",
    .lp,.word "RangeError",.comma,.lp,.rp] t | none
  let [] ← take (construct ++ [.word "langtag",.rp,.rp,.semi,.rc]) t | none
  return bad

def entries (repeated : Bool) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "validLanguageTags",.eq,.lc] ts
  let (xs,t) ← literal (if repeated then 11 else 8) t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "langtag",.comma,
    .word "canonical",.rb,.word "of",.word "Object",.dot,.word "entries",.lp,
    .word "validLanguageTags",.rp,.rp,.lc] t
  let t ← if repeated then take (assertion "canonical") t else some t
  let t ← take (assertion "langtag" ++ [.rc]) t
  if repeated then return .entries true xs (← negative t)
  guard t.isEmpty
  return .entries false xs []

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "locale",_⟩::_ => Read.either ts
  | ⟨.word "var",_⟩::⟨.word "testData",_⟩::_ => Read.array true ts
  | ⟨.word "const",_⟩::⟨.word "regularGrandfathered",_⟩::_ => Read.array false ts
  | ⟨.word "const",_⟩::⟨.word "validLanguageTags",_⟩::_ => Read.entries false ts <|> Read.entries true ts
  | _ => none
end JsProof.Test262.IntlTagOrder
