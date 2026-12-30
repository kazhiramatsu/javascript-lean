import Test262IntlFirstDayTable

/-!
Every statement and both template substitutions are consumed.
Message wording may disagree with the assertion. Only the actual
method/getter in the expression determines what was observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values


open PromiseMethod (take)
private def ascii (s : String) := (bytes s).map Char.toNat
open JsProof.Test262.Runtime (Lexeme)

namespace Read
def access (f : Form) (second upper : Bool) (t : Tokens) : Option Tokens := do
  let named := if f.useOption then "firstDayOfWeek" else "id"
  let ref := if upper then "upperCase" else named
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "Intl",.dot,
    .word "Locale",.lp] t
  let t ← if f.useOption then
      take ([.str (ascii (if second then "en-u-fw-WED" else "en")),.comma,.lc,.word named] ++
        (if upper then [.colon,.word ref] else []) ++ [.rc]) t
    else take [.word ref] t
  take ([.rp,.dot] ++ f.field ++ [.comma,.word "expected",.comma,.word "#msg",.word ref,.rp,.semi]) t

def assertions (f : Form) (t : Tokens) : Option Form := do
  let t ← access f false false t
  let t ← if f.useOption then access f true false t else pure t
  let t ← if f.useWeek then pure t else do
    let t ← take [.word "let",.word "upperCase",.eq] t
    let t ← if f.useOption then take [.word "String",.lp,.word "firstDayOfWeek",.rp] t
      else take [.word "id"] t
    access f false true (← take [.dot,.word "toUpperCase",.lp,.rp,.semi] t)
  let [] ← take [.rc] t | none
  return f

def body (name : String) (t : Tokens) : Option Form := do
  let variableName := if name = "validFirstDayOfWeekOptions" then "firstDayOfWeek" else "id"
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word variableName,.comma,.word "expected",
    .rb,.word "of",.word name,.rp,.lc] t
  match name with
  | "validIds" => assertions .id t
  | "validFirstDayOfWeekIds" => assertions .idWeek t
  | "validFirstDayOfWeekOptions" =>
    if let some f := assertions .option t then some f else
    if let some f := assertions .rendered t then some f else assertions .optionWeek t
  | _ => none
end Read

def parse : Tokens → Option Program
  | ⟨.word "const",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::⟨.lb,_⟩::t => do
    let (xs,t) ← Read.rows 65 t
    return ⟨← Read.body name t,xs⟩
  | _ => none

end JsProof.Test262.IntlFirstDay
