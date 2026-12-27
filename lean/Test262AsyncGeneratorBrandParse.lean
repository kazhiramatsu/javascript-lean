import Test262AsyncGeneratorBrandRead

/-!
The reader consumes both then calls after Promise.all and the complete script. Array holes, spread, trailing expressions and split arrows are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Destructuring.Read (take)

def more (scope : Setup) : Nat → Tokens → Option (List Call × Tokens)
  | _, ⟨.rb,_⟩ :: t => some ([],t)
  | _, ⟨.comma,_⟩ :: ⟨.rb,_⟩ :: t => some ([],t)
  | fuel+1, ⟨.comma,_⟩ :: t => do
    let (x,t) ← Read.call scope t
    let (xs,t) ← more scope fuel t
    return (x :: xs,t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (scope,t) ← Read.setup ts
  let (first,t) ← Read.call scope (← take [.word "var",.word "testPromises",.eq,.lb] t)
  let (rest,t) ← more scope t.length t
  let t ← Read.endLine t
  let t ← take [.word "Promise",.dot,.word "all",.lp,.word "testPromises",.rp,
    .dot,.word "then",.lp,.lp,.rp] t
  let t ← take [.arrow,.lc,.rc,.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp] (← Read.sameLine t)
  match t with
  | [] | [⟨.semi,_⟩] => return ⟨scope,first,rest⟩
  | _ => none

end JsProof.Test262.AsyncGeneratorBrand
