import Test262RegExpBufferTable

/-! Equational cuts for large nested loops. Both proof routes conclude
the same execute equation. A row is accepted only with every original
test argument, in the original table and order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

theorem each_step (a : Anchor) (xs : Table) (qs : Cases)
    (bound : allowed xs = true) (ok : xs.all (checkEach a qs) = true) :
    step a (some xs) (.each qs) = some (some xs) := by
  rw [step,bound,ok];rfl

theorem pair_step (a : Anchor) (xs : Table) (s : Text) (qs : Cases)
    (bound : allowed xs = true) (ok : xs.all (checkInner a s qs xs) = true) :
    step a (some xs) (.pairs s qs) = some (some xs) := by
  rw [step,bound,ok];rfl

theorem row (checkRow : Entry → Bool) (x : Entry) (xs : Table)
    (first : checkRow x = true) (tail : xs.all checkRow = true) :
    (x :: xs).all checkRow = true :=
  Bool.and_eq_true_iff.mpr ⟨first,tail⟩

theorem query_row (a : Anchor) (e : Env) (q : Query) (qs : Cases)
    (first : good a e q = true) (tail : qs.all (good a e) = true) :
    (q :: qs).all (good a e) = true :=
  Bool.and_eq_true_iff.mpr ⟨first,tail⟩

theorem more (a : Anchor) (x y z : Scope) (b : Block) (bs : Program)
    (first : step a x b = some y) (remaining : execute a y bs = some z) :
    execute a x (b :: bs) = some z := by
  rw [execute,first];exact remaining

def programText (s : String) : Option Program := do
  parse (← RegExpArrowScan.first s)

theorem checked_parts (a : Anchor) (s : String) (x y : Scope) (p : Program)
    (read : programText s = some p) (ran : execute a x p = some y) : Segment a s x y := by
  obtain ⟨ts,tokens,parsed⟩ := Assign.bind_some_iff.mp read
  exact ⟨_,.leaf tokens parsed,verified ran⟩

end JsProof.Test262.RegExpBufferTable
