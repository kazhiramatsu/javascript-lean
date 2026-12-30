import Test262IntlRejectSyntax

/-!
Match a whole helper call in a for-of head, destructure both bindings,
select the declared assertion class and the same locale operand, and
require an exact match with any earlier typeof assertion. Arrow line
terminators and stray tokens after each statement are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleErrors
open Values Objects


open PromiseMethod (take)
open IntlReject.Read (introSite call endAssert endBody)

abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

structure Program where
  site : Intl.Options.Site
  announced : Bool
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (stated,t) ← introSite ts
  let t ← take [.word "for",.lp,.word "const",.lb,.word "locales",.comma,.word "expectedError",
    .rb,.word "of",.word "getInvalidLocaleArguments",.lp,.rp,.rp,.lc,
    .word "assert",.dot,.word "throws",.lp,.word "expectedError",.comma] t
  let block := take [.word "function",.lp,.rp,.lc] t
  let t ← match block with
    | some r => some r
    | none => do
      let ⟨.arrow,false⟩::r ← take [.lp,.rp] t | none
      pure r
  let (p,t) ← call t
  guard (p.supportedLocales != block.isSome)
  if let some a := stated then guard (p = a)
  let t ← take [.word "locales"] t
  let t ← if block.isSome then endBody t else take [.rp] t
  let [⟨.rc,_⟩] ← endAssert t | none
  return ⟨p,stated.isSome⟩
end JsProof.Test262.IntlLocaleErrors
