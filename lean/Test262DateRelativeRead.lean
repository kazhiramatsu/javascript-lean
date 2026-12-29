import Test262DateRelativeRun
import Test262DateAppearanceRead

/-!
The staged helper's declaration must perform both Date reads, scale
the offset by one minute and branch on strict inequality. Only literal
message fragments are ignored on the unreachable throw path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateRelative
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (text)

abbrev lexAll := DateAppearance.lexAll

def binding (ts : Tokens) : Option Unit := do
  let t ← take [.word "function",.word "assertRelativeDateMs",.lp,.word "date",.comma,
    .word "expectedMs",.rp,.lc,.word "var",.word "actualMs",.eq,.word "date",.dot,
    .word "valueOf",.lp,.rp,.semi] ts
  let t ← take [.word "var",.word "localOffset",.eq,.word "date",.dot,
    .word "getTimezoneOffset",.lp,.rp,.star,.number 60000,.semi] t
  let ⟨.word "new",false⟩::t ← take [.word "if",.lp,.word "actualMs",.minus,
    .word "localOffset",ForInGuard.ne,.word "expectedMs",.rp,.lc,.word "throw"] t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  let (_,t) ← text (← take [.plus,.word "date",.plus] t)
  let (_,t) ← text (← take [.plus,.word "expectedMs",.plus] t)
  let [] ← take [.rp,.semi,.rc,.rc] t | none
  return ()

def helper (source : String) :=
  match lexAll source with
  | .ok ts => decide (binding ts = some ())
  | .error _ => false

def Declared (source : String) := ∃ ts, lexAll source = .ok ts ∧ binding ts = some ()

theorem declared {source} (ok : helper source = true) : Declared source := by
  cases st : lexAll source with
  | error => rw [helper,st] at ok; cases ok
  | ok ts => rw [helper,st] at ok; exact ⟨ts,st,of_decide_eq_true ok⟩

def integer : Reader Int
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do
    guard (n != 0)
    return (-(Int.ofNat n),t)
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def row (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "assertRelativeDateMs",.lp,.word "new",.word "Date",.lp] ts
  let (args,t) ← DateAppearance.digits 7 t
  let p ← DateAppearance.parts args
  let (e,t) ← integer (← take [.comma] t)
  return (⟨p,e⟩,← take [.rp,.semi] t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    return r::(← rows n t)

def parse (ts : Tokens) : Option Program := do
  let p ← rows 30 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateRelative
