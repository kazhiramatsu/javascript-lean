import Test262AsyncYieldStarReadClient

/-!
The first request must be next. Thereafter a repeated return or throw is looked up on demand. The next-only path reuses its acquired next method. All actual arguments are retained separately from the selected method plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Destructuring.Read (take)
open AsyncDelegate (numberCheck afterCount)

def plan (op : Method) : List Method :=
  match op with
  | .next => [.next,.next]
  | k => [.next,k,k]

def parse (ts : Tokens) : Option Program := do
  let (setup,t) ← Read.setup ts
  let ((form,body),t) ← AsyncGeneratorForm.generator Read.body t
  guard (body.tail.isSome == (setup.method != .leave))
  let (n,t) ← Read.number (← take [.word "assert",.dot,.word "sameValue",.lp,.word "log",
    .dot,.word "length",.comma] t)
  let (requests,t) ← Read.rounds 3 (← AsyncDelegate.message t)
  guard (requests.map (fun x => x.request.method) = plan setup.method)
  let (count,t) ← numberCheck "callCount" t
  let [] ← afterCount form t | none
  return ⟨setup,form,body,n,requests,count⟩

theorem initial_arguments (op : Method) :
    (plan op).head? = some .next ∧
      (plan op).length = (if op == .next then 2 else 3) := by
  cases op <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncYieldStar
