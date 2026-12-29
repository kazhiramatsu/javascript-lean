import Test262HTMLDDAProtocolRun
import Test262StringHookInputs
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Require the descriptor getter to increment the captured counter
once and return the same binding that occurs as the method argument.
Only empty-string receivers with the replacement/limit argument
omitted are in the supported host contract. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAProtocol
open BoundInvocation (Input Reader scalar)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)
open Objects.Strings.Protocol (Method)
abbrev lexAll := BoundInvocation.lexAll

structure Names where
  target : String
  counter : String
  hook : String

def setup (ts : Input) : Option (Names × Input) := do
  let .word "var" :: .word x :: t := ts | none
  let .word n :: t ← consume [.eq,.word "$262",.dot,.word "IsHTMLDDA",.semi,.word "var"] t | none
  guard (BoundInvocation.distinct [x,n] &&
    ![x,n].any (fun a => ["Object","Symbol","$262","assert"].contains a))
  let .word hk :: t ← consume [.eq,.number 0,.semi,.word "Object",.dot,.word "defineProperty",
    .lp,.word x,.comma,.word "Symbol",.dot] t | none
  let t ← consume [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,
    .word n,.addEq,.number 1,.semi,.word "return",.word x,.semi,.rc,.comma,
    .word "configurable",.colon,.word "true"] t
  let t := match t with | .comma :: tail => tail | _ => t
  return (⟨x,n,hk⟩,← consume [.rc,.rp,.semi] t)

def assertion := consume [.word "assert",.dot,.word "sameValue",.lp]

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let (names,t) ← setup (ts.map Runtime.Token.lexeme)
  let .str [] :: .dot :: .word m :: t ← assertion t | none
  let method ← StringHook.Parser.method m
  guard (names.hook == (StringEdition.identifierOf method.hook).name)
  let t ← consume [.lp,.word names.target,.rp,.comma] t
  let (expected,t) ← scalar t
  let t ← assertion (← PrototypeGlobals.finish t)
  let t ← consume [.word names.counter,.comma] t
  let (count,t) ← scalar t
  let [] ← PrototypeGlobals.finish t | none
  return ⟨method,expected,count⟩

theorem restricted {ts p} (ok : parse ts = some p) : lines ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact GeneratorMeta.guarded valid

end JsProof.Test262.HTMLDDAProtocol
