import Test262DateOffsetGridTotals
import Test262StringLiteralScan

/-! Only a single direct invocation with decimal numeric literals,
one-based shard number and denominator eight can be certified. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)

abbrev lexAll := StringLiteralScan.lexAll

structure Program where
  part : Nat
  deriving Lean.ToExpr

def parse (ts : Lex.Tokens) : Option Program :=
  match ts.map Lex.Token.kind with
  | [.word "runDSTOffsetCachingTestsFraction",.lp,.decimal p,.comma,.decimal 8,.rp,.semi] =>
    some ⟨p⟩
  | _ => none

def check (p : Program) : Bool := decide (1 ≤ p.part ∧ p.part ≤ 8)

end JsProof.Test262.DateOffsetGrid
