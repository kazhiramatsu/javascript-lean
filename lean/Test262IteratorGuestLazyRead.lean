import Test262IteratorGuestTerms

/-! A single guest prototype supplies all methods. Distinct local
bindings identify the source, helper and expected-value loop. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorGuestLazy
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume bool lines)
open IteratorEager (literal)
open IteratorGuest (declaration header doneRead arrayRead closing)

abbrev lexAll := IteratorGuest.lexAll

def prototype : Reader String
  | .word "const" :: .word g :: .eq :: t => do
    let t ← consume [.word "$262",.dot,.word "createRealm",.lp,.rp,
      .dot,.word "global",.dot,.word "Iterator",.dot,.word "prototype",.semi] t
    return (g,t)
  | _ => none

def advance (j : String) := consume [.word "const",.lc,.word "done",.comma,.word "value",.rc,.eq,
  .word j,.dot,.word "next",.lp,.rp,.semi]

def finalRead (j : String) (ts : Input) : Option IteratorFrom.ObjectResult := do
  let .word b :: t ← doneRead (← advance j ts) | none
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "value",.comma] (← closing t)
  let (v,.rp :: .semi :: .rc :: []) ← scalar t | none
  return ⟨← bool b,v⟩

def decode (ts : Input) : Option Program := do
  let (g,t) ← prototype ts
  let ((m,qs),t) ← declaration t
  let .word "const" :: .word i :: .eq :: t ← header m t | none
  let (xs,t) ← literal t
  let .word "const" :: .word j :: .eq :: t ← consume [.semi] t | none
  let t ← consume [.word g,.lb,.word "method",.rb,.dot,.word "call",.lp,.word i,.comma,
    .word "arg",.rp,.semi] t
  let .word x :: .word "of" :: t ← consume [.word "for",.lp,.word "const"] t | none
  guard (distinct [g,m,i,j,x,"method","done","arg","value"])
  let (ys,.rp :: .lc :: t) ← IteratorEager.arrayItems 12 (← consume [.lb] t) | none
  let .word b :: t ← doneRead (← advance j t) | none
  let t ← arrayRead (← closing t)
  let t ← consume [.word x,.rp,.semi,.rc] t
  return ⟨qs,xs,ys,← bool b,← finalRead j t⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorGuestLazy
