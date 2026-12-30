import Test262IntlReceiverCallsParse
import Test262IntlResultOrderRead

/-!
Only three exact diagnostic templates are supported. Their sentinels
cannot be produced by an identifier. The expression calls the
unshadowed intrinsic String on the current target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects


namespace Read
def label (a : API) := a.name ++ if a.getter then " getter" else ""
def marker (a : API) := "#message:" ++ label a
def template (a : API) :=
  bytes ("Calling " ++ label a ++ " on ${String(target)} should throw a TypeError.`")

def message : List API → List Char → Option (Runtime.Lex.Part × List Char)
  | [],_ => none
  | a::rest,s => match IntlResultOrder.Read.dropExact (template a) s with
    | some tail => some (.symbol (.word (marker a)),tail)
    | none => message rest s

def token (line : Bool) (c : Char) (rest : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '`' then message [.numberFormat,.numberParts,.numberResult] rest
  else PromiseMethod.extra line c rest

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (part,rest) ← token line c cs
    return part.emit line (← scan n part.after rest)

end Read

def lexAll (body : String) : Result Tokens :=
  let input := bytes body
  match Read.scan (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported receiver check token"
end JsProof.Test262.IntlReceiverCalls
