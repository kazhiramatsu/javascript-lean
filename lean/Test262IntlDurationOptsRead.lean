import Test262IntlDurationOptsSchedule
import Test262IntlTestStringRead

/-!
Every sample, expected fallback and call is required. The reader also admits sublists for independent syntax controls. The final verifier requires the entire ordered sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


open Intl.Duration (Axis)
open IntlTestString.Read (literal literals Words)
abbrev Tokens := Runtime.Tokens
abbrev Program := List Axis
abbrev lexAll := PromiseMethod.lexAll

def args (k : Axis) : Words :=
  [.word "testOption",.lp,.word "Intl",.dot,.word "DurationFormat",.comma,
   literal k.name,.comma,literal "string",.comma,.lb] ++ literals (values k) ++
  [.rb,.comma,literal "short",.rp,.semi]

def one (ts : Tokens) : Option (Axis × Tokens) :=
  all.findSome? (fun k => do return (k,← PromiseMethod.take (args k) ts))

def many : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (k,rest) ← one ts
    return k::(← many n rest)

def parse (ts : Tokens) := many all.length ts

end JsProof.Test262.IntlDurationOpts
