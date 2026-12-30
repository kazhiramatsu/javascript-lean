import Test262IntlRelativeMatchLex

/-!
Check both receivers, argument order, the diagnostic binding names
and all compared property reads. A name is an ordinary string literal
or comes from String(input) on omission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)
open IntlRelative (Method)
open IntlRelative.Parse (input second signed setup items)
open IntlConstruction.Read (assertion ascii)

namespace Read

def text : Tokens → Option (Text × Tokens)
  | ⟨.str unit,_⟩::t => some (unit,t)
  | _ => none

def labels : Tokens → Option (Option Text × Tokens)
  | ⟨.rb,_⟩::t => some (none,t)
  | ⟨.comma,_⟩::⟨.str label,_⟩::⟨.rb,_⟩::t => some (some label,t)
  | _ => none

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  let (v,t) ← input (← take [.lb] ts)
  let (n,t) ← signed (← take [.comma] t)
  let (name,t) ← labels t
  return (⟨v,n,name⟩,t)

def unit (ts : Tokens) : Option (Case × Tokens) := do
  let (units,t) ← items text 16 (← take [.word "const",.word "units",.eq,.lb] ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.word "unit",.word "of",.word "units",.rp,.lc] t
  return (.unit units,t)

def numbers (ts : Tokens) : Option (Case × Tokens) := do
  let (rows,t) ← items trial 24 (← take IntlRelative.Parse.values ts)
  let t ← IntlRelative.Parse.loop [.lb,.word "input",.comma,.word "number",.comma,.word "name",
    .eq,.word "String",.lp,.word "input",.rp,.rb] (← take [.semi] t)
  return (.numeric rows,t)

def name (isUnit left : Bool) : String :=
  if isUnit then if left then "plural" else "singular"
  else if left then "actual" else "expected"

def tag (isUnit indexed : Bool) : Lexeme :=
  .word (if isUnit then if indexed then "#unit.i" else "#unit"
         else if indexed then "#numeric.i" else "#numeric")

def expr (isUnit left : Bool) (m : Method) :=
  let args := if isUnit then
      [Lexeme.number 3,.comma,.word "unit"] ++ (if left then [.plus,.str (ascii "s")] else [])
    else [.word (if left then "input" else "number"),.comma,second]
  [.word "rtf",.dot,.word m.name,.lp] ++ args ++ [.rp]

def direct (u : Bool) (ts : Tokens) : Option Unit := do
  let t ← take (assertion ++ expr u true .format ++ [.comma] ++ expr u false .format ++
    [.comma,tag u false,.rp]) ts
  let [] ← take [.rc] t <|> take [.semi,.rc] t | none

def assign (u left : Bool) : List Lexeme :=
  [.word "const",.word (name u left),.eq] ++ expr u left .parts ++ [.semi]

def access (u left index : Bool) (k : String) : List Lexeme :=
  [.word (name u left)] ++ (if index then [.lb,.word "i",.rb] else []) ++ [.dot,.word k]

def same (u index : Bool) (k : String) :=
  assertion ++ access u true index k ++ [.comma] ++ access u false index k ++
    [.comma,tag u index,.rp,.semi]

def parts (u : Bool) (ts : Tokens) : Option Unit := do
  let t ← take (assign u true ++ assign u false ++ same u false "length") ts
  let t ← take ([.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",
    .word "#less"] ++ access u true false "length" ++ [.semi,.increment,.word "i",.rp,.lc]) t
  let [] ← take (same u true "type" ++ same u true "value" ++ same u true "unit" ++ [.rc,.rc]) t | none
end Read

def parse (ts : Tokens) : Option Program := do
  let (probe,t) ← setup ts
  let (test,t) ← Read.unit t <|> Read.numbers t
  let u := match test with | .unit _ => true | _ => false
  if (Read.direct u t).isSome then return ⟨probe,.format,test⟩
  Read.parts u t
  return ⟨probe,.parts,test⟩
end JsProof.Test262.IntlRelativeMatch
