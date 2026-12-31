import Test262IntlSpeedSpacingHelper

/-!
Bind the number parts, prefix/suffix labels and their distinct
separators. The two routes differ in the comparison helper and in the
presence of the interpolated number/width diagnostic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeedSpacing
open Values Objects


open Intl.Speed (Width Table)
open Intl.SpeedSpacing
open PromiseMethod (take Reader)
open IntlSpeed.Read (lit)
open IntlNumeral.Read (text)

def templated : Reader String
  | ⟨.word name,_⟩::t => some (name,t)
  | _ => none

def footer (l : Place) (ps : Bool) (ts : Tokens) : Option Unit := do
  let (site,t) ← IntlSpeed.Read.construct .speed (← take IntlSpeed.Read.inner ts)
  guard (site = l.locale)
  let diagnostic := if ps then [Runtime.Lexeme.comma,
    IntlNumeral.Read.template "${number} ${unitDisplay}"] else []
  let [] ← take (IntlSpeed.Read.checkCall ps ++ diagnostic ++ [.rp,.semi,.rc,.rc]) t | none
  return ()

def stringCase (ts : Tokens) : Option Program := do
  let (l,t) ← locale ts
  let (rows,t) ← IntlSpeed.Read.rows templated t
  let _ ← footer l false (← take (IntlSpeed.Read.outer "expectedData") t)
  return .string l rows

def result (w : Width) (ts : Tokens) : Option (Names × Tokens) := do
  let (a,t) ← text (← take [lit w.label,.colon,.word "addUnitParts",.lp,.word "numberParts",
    .comma,.word (w.label++"Sep"),.comma] ts)
  let (b,t) ← text (← take [.comma] t)
  return (⟨a,b⟩,← take [.rp,.comma] t)

def row (ts : Tokens) : Option (PartsRow × Tokens) := do
  let (x,t) ← IntlSpeed.Read.number (← take [.lb] ts)
  let (ps,t) ← IntlSpeed.Read.output (← take [.comma] t)
  return ((x,ps),← take [.rb] (IntlNumeral.Read.comma t))

def partsCase (ts : Tokens) : Option Program := do
  let (l,t) ← locale (← helpers ts)
  let (xs,t) ← IntlNumeral.Read.rows row 6 (← take [.word "const",.word "tests",.eq,.lb] t)
  let t ← take ([.semi] ++ IntlSpeed.Read.outer "numberParts" ++
    [.word "const",.word "expectedData",.eq,.lc]) t
  let (a,t) ← result .short t
  let (b,t) ← result .narrow t
  let (c,t) ← result .long t
  let _ ← footer l true (← take [.rc,.semi] t)
  return .parts l xs ⟨a,b,c⟩

def parse (ts : Tokens) := stringCase ts <|> partsCase ts
end JsProof.Test262.IntlSpeedSpacing
