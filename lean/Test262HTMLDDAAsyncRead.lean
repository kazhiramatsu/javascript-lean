import Test262HTMLDDAAsyncRun
import Test262PrototypeGuardsTerms

/-! No line terminator is permitted after async, throw or return.
Every lexical reference in both methods and the two reactions is
matched before the unreachable body and diagnostic text are erased. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAAsync
open BoundInvocation (Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def lexAll := BoundInvocation.lexAll

def distinct (xs : List String) : Bool :=
  BoundInvocation.distinct xs && xs.all fun x =>
    !["await","yield","Test262Error","assert","Symbol","TypeError","RangeError"].contains x

def restricted : Tokens → Bool
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: rest => PrototypeGuards.lines rest
  | _ => false

def reportTerms (names : List String) (ts : Input) : Option Program := do
  let .word e :: t ← consume [.dot,.word "then",.lp,.word "$DONE",.comma,
    .word "function",.lp] ts | none
  guard (distinct (e::names))
  let .word ty :: .comma :: .str a :: .plus :: .str b :: .plus :: .str c :: t ←
    consume [.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,.word e,.dot,
      .word "constructor",.comma] t | none
  guard (ty == "TypeError" || ty == "RangeError")
  let [] ← consume [.plus,.word e,.rp,.semi,.rc,.rp,.dot,.word "then",.lp,.word "$DONE",
    .comma,.word "$DONE",.rp,.semi] t | none
  return ⟨ty == "TypeError",a.length+b.length+c.length⟩

def loop (fn x obj : String) (ts : Input) : Option Program := do
  let .str _ :: t ← consume [.lp,.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp] ts
    | none
  let .word item :: t ← consume [.rp,.semi,.rc,.comma,.rc,.semi,
    .word "for",.word "await",.lp,.word "var"] t | none
  let .str _ :: .semi :: .word "return" :: .str _ :: t ←
    consume [.word "of",.word obj,.rp,.word "return"] t | none
  let t ← consume [.semi,.rc,.word fn,.lp,.rp] t
  reportTerms [fn,x,obj,item] t

def parse (ts : Tokens) : Option Program := do
  guard (restricted ts)
  let .word "async" :: .word "function" :: .word fn :: .lp :: .rp :: .lc ::
    .word "var" :: .word x :: t := ts.map Runtime.Token.lexeme | none
  let .word obj :: t ← consume [.eq,.word "$262",.dot,.word "IsHTMLDDA",.semi,.word "var"] t
    | none
  let t ← consume [.eq,.lc,.lb,.word "Symbol",.dot,.word "asyncIterator",.rb,.colon,.word x,
    .comma,.word "get",.lb,.word "Symbol",.dot,.word "iterator",.rb] t
  loop fn x obj t

theorem lines {ts p} (ok : parse ts = some p) : restricted ts = true := by
  unfold parse at ok
  obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact GeneratorMeta.guarded yes

end JsProof.Test262.HTMLDDAAsync
