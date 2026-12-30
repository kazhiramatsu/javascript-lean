import Test262RegExpCaseTableRun

/-! Prove each row of the same parsed query set once. The outer walk
and the exact order of the row list remain separate obligations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseTable
open Objects
open Values (Text)
open Iteration
open Iteration.BindTriple (Triple ops layout)
open RegExpCaseProbe (Site)
open TypedArrayBrands (Tokens Reader)

structure Receipt (qs : List Query) where
  rows : List Row
  tested : rows.all (Row.check qs) = true

def empty (qs : List Query) : Receipt qs := ⟨[],rfl⟩

theorem more (ok : Row.check qs r = true) (rest : rows.all (Row.check qs) = true) :
    (r :: rows).all (Row.check qs) = true := Bool.and_eq_true_iff.mpr ⟨ok,rest⟩

def push (qs : List Query) (r : Row) (ok : Row.check qs r = true) (tail : Receipt qs) :
    Receipt qs :=
  ⟨r :: tail.rows,more ok tail.tested⟩

theorem complete (p : Program) (receipt : Receipt p.queries)
    (same : receipt.rows = p.rows) (loop : outer p.rows = true) : check p = true := by
  have all := receipt.tested
  rw [same] at all
  exact Bool.and_eq_true_iff.mpr ⟨loop,all⟩

end JsProof.Test262.RegExpCaseTable
