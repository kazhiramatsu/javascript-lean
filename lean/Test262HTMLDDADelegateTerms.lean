import Test262HTMLDDADelegateRun
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Read self-iteration and next as ordinary methods. The fallback
writes exactly one captured binding. No unrelated method or
additional initializer is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADelegate
open BoundInvocation (Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.word "yield",_⟩ :: ⟨_,true⟩ :: _ | ⟨.arrow,true⟩ :: _ => false
  | _::ts => lines ts
  | [] => true

def distinct (names : List String) := BoundInvocation.distinct names &&
  names.all fun x => !["yield","arguments","assert","RangeError","TypeError","Symbol"].contains x

def endObject : Input → Option Input
  | .comma :: .rc :: more | .rc :: more => some more
  | _ => none

def resultFields (finished : Bool) (rest : Input) : Option Input :=
  consume [.lc,.word "done",.colon,.word (if finished then "true" else "false"),.rc] rest

def iterator (f : Form) (aliasName count : String) (ts : Input) : Option Input := do
  let t ← consume [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "return",.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc,.word "return"] ts
  let t ← match current f with
    | none => consume [.lc,.rc] t
    | some b => resultFields b t
  let t ← consume [.semi,.rc,.comma] t
  match f with
  | .leave => endObject (← consume [.word "return",.colon,.word aliasName] t)
  | .counter | .flag =>
    let t ← consume [.word "throw",.colon] t
    let t ← match f with
      | .flag => consume [.word "$262",.dot,.word "IsHTMLDDA"] t
      | _ => consume [.word aliasName] t
    let t ← consume [.comma,.word "return",.lp,.rp,.lc,.word count] t
    let t ← match f with
      | .flag => consume [.eq,.word "true"] t
      | _ => consume [.addEq,.number 1] t
    let t ← resultFields (match f with | .counter => true | _ => false)
      (← consume [.semi,.word "return"] t)
    endObject (← consume [.semi,.rc] t)

def beginAssertion (ts : Input) : Option (Bool × Input) := do
  let .word ty :: .comma :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (ty == "TypeError" || ty == "RangeError")
  return (ty == "TypeError",t)

def observe (count : String) (flag : Bool) (ts : Input) : Option Bool := do
  let value :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word count,.comma] ts | none
  let [] ← PrototypeGlobals.finish t | none
  match flag,value with
  | true,.word "true" | false,.number 1 => return true
  | true,.word "false" | false,.number 0 => return false
  | _,_ => none

def firstNext (g : String) (ts : Input) : Option (Bool × Input) := do
  beginAssertion (← consume [.semi,.word g,.dot,.word "next",.lp,.rp,.semi] ts)

end JsProof.Test262.HTMLDDADelegate
