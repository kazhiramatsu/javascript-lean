import Test262IntlOptionsProjectedSyntax

/-!
Read independent constructor calls, conditional compact display, the
property helper and object-valued options. Consume both nested loops,
including checks of absent fields and every diagnostic argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionsProjected
open Values Objects


open Intl.OptionsProjected
open Intl.Options.Choice (Input)
open Intl.Options (ascii)
open PromiseMethod (Reader take)
namespace Read

def forms : Reader (List Form) := fun ts => do
  let t ← take [.word "for",.lp,.word "const",.word "notation",.word "of",
    .lb,.word "undefined",.comma,literal "standard",.comma,literal "scientific",.comma,
    literal "engineering",.rb,.rp,.lc] ts
  return ([.undef,.standard,.scientific,.engineering],t)

def hidden (ts : Tokens) : Option Program := do
  let (fs,t) ← forms ts
  let (xs,t) ← rows term 3 (← take [.word "for",.lp,.word "const",.word "value",.word "of",.lb] t)
  guard (xs.length = 3)
  let [] ← take (([.rp,.lc] : Words) ++ init ++ [.word "notation",.comma,.word "compactDisplay",
    .colon,.word "value"] ++ finish ++ guarded "compactDisplay" false ++ [.rc,.rc]) t | none
  return ⟨false,fs.flatMap fun f => xs.map fun x => ⟨.compact f,x,.field (some false) none⟩⟩

def declared : Words := [.word "const",.word "options",.eq] ++ create ++ [.word "notation"]
def tail : Words := [.comma,.word "compactDisplay",.colon,literal "long",.comma,.rc,.rp] ++ resolved
def hasKey : Words := same ++ [literal "compactDisplay",.word "in",.word "options",.comma]
def selected : Words := same ++ [.word "options",.dot,.word "compactDisplay",.comma]

def visibility (ts : Tokens) : Option Program := do
  let (fs,t) ← forms ts
  let t ← take (declared ++ tail ++ hasKey ++ [.word "false",.comma,
    template "There should be no compactDisplay property with notation=${notation}",.rp,.semi] ++
    selected ++ [.word "undefined",.comma,
    template "The compactDisplay property should be undefined with notation=${notation}",.rp,.semi,.rc]) t
  let [] ← take (declared ++ [.colon,literal "compact"] ++ tail ++ hasKey ++ [.word "true",.comma,
    literal "There should be a compactDisplay property with notation=compact",.rp,.semi] ++
    selected ++ [literal "long",.comma,
    literal "The compactDisplay property should be defined with notation=compact",.rp,.semi]) t | none
  let long := ascii "long"
  return ⟨false,fs.map (fun f => ⟨.compact f,.string long,.field (some false) none⟩) ++
    [⟨.compact .compact,.string long,.field (some true) (some long)⟩]⟩

def rounding : Bool → Reader Query := fun empty ts => do
  let t ← take (([.word "options",.eq] : Words) ++ create) ts
  let (x,u) ← if empty then some (Input.missing,t)
    else term (← take [.word "roundingMode",.colon] t)
  let (y,w) ← text (← take (([.rc,.rp] : Words) ++ resolved ++ same ++ [.word "options",
    .dot,.word "roundingMode",.comma]) u)
  let more : Words := if empty then [.comma,literal "default"] else []
  return (⟨.rounding empty,x,.field none (some y)⟩,← take (more ++ [.rp,.semi]) w)

def assignments : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | n+1,ts => do
    let (x,t) ← rounding false ts
    let (xs,v) ← assignments n t
    return (x::xs,v)

def modes (ts : Tokens) : Option Program := do
  let (first,t) ← rounding true (← take [.word "var",.word "options",.semi] ts)
  let (rest,[]) ← assignments 9 t | none
  return ⟨false,first::rest⟩

def descriptor (ts : Tokens) : Option Program := do
  let (x,t) ← term (← take (init ++ [.word "signDisplay",.colon]) ts)
  let (v,u) ← text (← take (([.comma] : Words) ++ finish ++ [.word "verifyProperty",.lp,
    .word "resolvedOptions",.comma,literal "signDisplay",.comma,.lc,.word "value",.colon]) t)
  let [] ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",
    .colon,.word "true",.comma,.word "configurable",.colon,.word "true",.rc,.rp,.semi] u | none
  return ⟨true,[⟨.sign,x,.probe v⟩]⟩

def validHead : Words := [.semi,.word "for",.lp,.word "const",.lb,.word "validOption",
  .comma,.word "expected",.rb,.word "of",.word "validOptions",.rp,.lc] ++ init ++ [literal "style",.colon]

def style : Words := [ .word "validOption",.comma,literal "unit",.colon,literal "gigabit" ] ++
  finish ++ readback "style" "expected" ++ [.rc]

def currency : Words := [literal "currency",.comma,literal "currency",.colon,literal "EUR",
  .comma,literal "currencyDisplay",.colon,.word "validOption",.comma] ++ finish ++
  readback "currencyDisplay" "expected" ++ [.rc,.word "for",.lp,.word "const",.lb,.word "validOption",
    .rb,.word "of",.word "validOptions",.rp,.lc] ++ init ++ [literal "style",.colon,
    literal "percent",.comma,literal "currencyDisplay",.colon,.word "validOption",.comma] ++
    finish ++ readback "currencyDisplay" "undefined" ++ [.rc]

def objects (ts : Tokens) : Option Program := do
  let (xs,t) ← IntlChoice.Read.rows 4 (← take [.word "const",.word "validOptions",.eq,.lb] ts)
  guard (xs.length = 3)
  let t ← take validHead t
  if let some [] := take style t then
    return ⟨false,xs.map fun r => ⟨.style,r.input,.field none (some r.expected)⟩⟩
  let [] ← take currency t | none
  return ⟨false,xs.map (fun r => ⟨.currency true,r.input,.field none (some r.expected)⟩) ++
    xs.map (fun r => ⟨.currency false,r.input,.field none none⟩)⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.table ts <|> Read.hidden ts <|> Read.visibility ts <|> Read.modes ts <|>
  Read.descriptor ts <|> Read.objects ts
end JsProof.Test262.IntlOptionsProjected
