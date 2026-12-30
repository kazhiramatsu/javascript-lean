import Test262RegExpBracedRun
import Test262StringBracedLiteral

/-! Lex the bounded outer source. Match the sole generated expression
by tokens and exact delimiters. The length proof and matcher rules
derive its result separately from the text of the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

open StringBraced (Source cut eat optional untilByte)

def quoted : Source Text
  | '"' :: cs => Text.quoted '"' cs
  | '\'' :: cs => Text.quoted '\'' cs
  | _ => none

def amount (cs : List Char) : Option Nat := do
  if cs.isEmpty then none else
  if cs.head? == some '0' && cs.length > 1 then none else
    let n ← decimal 0 (cs.map Char.toNat)
    if n ≤ 64 then return n else none

def piece (cs : List Char) : Option (Piece × List Char) := do
  let (first,tail) ← quoted cs
  let (plus,rest) := optional " + " tail
  if plus || (eat ".repeat(" rest).isSome then
    let (unit,left) ← if plus then quoted rest else some (first,rest)
    let next ← eat ".repeat(" left
    let (ds,last) ← untilByte ')' [] next
    return (.repeatText (if plus then first else []) unit (← amount ds),last)
  else return (.literal first,tail)

def generatedSource (direct : Bool) (cs : List Char) : Option (Origin × List Char) := do
  let first ← if direct then eat "eval(`/" cs else eat "new RegExp(`" cs
  let (box,rest) := optional "[" first
  let more ← eat r#"\\u{${"0".repeat(Math.pow(2, 24)) + "1234"}}"# rest
  let tail ← if box then eat "]" more else some more
  let last ← if direct then eat "/u`)" tail else eat "`, \"u\")" tail
  return (.generated ⟨direct,box⟩,last)

def origin : Source Origin
  | '/' :: cs => do
    let (body,tail) ← untilByte '/' [] cs
    let (full,rest) := optional "u" tail
    return (.literal (47 :: (body.map Char.toNat ++ if full then [47,117] else [47])),rest)
  | cs => do
    if let some call := generatedSource true cs then return call
    if let some call := generatedSource false cs then return call
    let first ← eat "new RegExp(" cs
    let (body,tail) ← quoted first
    return (.construct body,← eat ", \"u\")" tail)

def malformed (cs : List Char) : Option Fault := do
  let first ← eat "assert.throws(SyntaxError, () => eval(`/" cs
  let (box,tail) := optional "[" first
  let body ← eat "\\\\u{" tail
  let (ds,endCs) ← untilByte '/' [] body
  guard (endCs = ['u','`',')',')',';'])
  let rev ← if box then eat "]" ds.reverse else some ds.reverse
  let bad := match rev with
    | '}' :: more => StringBraced.Fault.mk more.reverse true
    | _ => StringBraced.Fault.mk rev.reverse false
  guard (bad.payload.all allowedChar)
  return ⟨box,bad⟩

end JsProof.Test262.RegExpBraced
