import Test262IntlPluralExact

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.IntlPluralExact.Tests
open Values Objects
open Intl.PluralExact
open Intl.Options (ascii)

example : certify false .special = true := by kernel_rfl
example : certify true .special = false := rfl
example : certify false (.compare false ⟨[ascii "az"],[2]⟩) = false := rfl
example : certify true (.compare false ⟨[],[1]⟩) = false := rfl
example : certify true (.compare true ⟨[ascii "es"],[9007199254740992]⟩) = false := by kernel_rfl
example : certify true (.compare true ⟨[ascii "aa",ascii "bb"],[0,7,10,10^6]⟩) = true := by kernel_rfl
example : certify true (.compare false ⟨[ascii "a-"],[3]⟩) = false := by kernel_rfl

def readSample (s : String) : Option Samples := do
  let .ok ts := lexAll s | none
  let (a,[]) ← sampling ts | none
  return a

example : readSample "const locales=['it',];const numbers=[1e5,2,];" =
    some ⟨[ascii "it"],[100000,2]⟩ := by kernel_rfl
example : readSample "const locales=['it',];const numbers=[1e5n,2,];" = none := by kernel_rfl
example : readSample "const locales=['it',];const numbers=[2,];;" = none := by kernel_rfl
example : (lexAll "`unknown ${n}`").toOption.isSome = false := by kernel_rfl

example (ops : Strings.Ops Unit) (h : Heap Unit) (rules : Rules) :
    single rules (initializedAt 3) ops h (.object 3) (big 7) =
      some (.normal (rules.cardinal 7),h) := scalar (ready _) (Intl.MathRange.big ops h _) _
example (ops : Strings.Ops Unit) (h : Heap Unit) (k : Proceed Unit Nat) :
    prior (initializedAt 3) ops h (.object 3) (big 7) none k = some (.typeError,h) :=
  (former (ops:=ops) (h:=h) (n:=7) (m:=2) (ready 3) Nat k).1

end JsProof.Test262.IntlPluralExact.Tests

#print axioms JsProof.Test262.IntlPluralExact.passBoth
#print axioms JsProof.Test262.IntlPluralExact.verified
#print axioms JsProof.Objects.Intl.PluralExact.former
#print axioms JsProof.Objects.Intl.PluralExact.same
#print axioms JsProof.Objects.Intl.PluralExact.sameRange
