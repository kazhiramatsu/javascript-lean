import Test262StringReplaceMatrixGroups

/-! Erase trivia only between complete productions. A successful read
must consume the whole script. No result or assertion is silently lost. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def beginScript (items : Program) := take declarations (significant items)

def produced (items : Program) : Option Plan := do
  let body ← beginScript items
  let (as,rest) ← actions 64 [] body
  let (rs,tail) ← rows 64 [] rest
  let gs ← groups 64 [] tail
  return ⟨as,rs,gs⟩

def check (items : Program) := (produced items).any Plan.check

def Verified (items : Program) := ∃ plan, produced items = some plan ∧ Completed plan

theorem verified {items : Program} (ok : check items = true) : Verified items := by
  unfold check at ok
  cases result : produced items with
  | none => rw [result] at ok;cases ok
  | some p => rw [result] at ok;exact ⟨p,result,completed ok⟩

theorem assembled (items body middle last : Program) (as : List Action) (rs : List Row)
    (gs : List Loop) (start : beginScript items = some body)
    (front : actions 64 [] body = some (as,middle)) (table : rows 64 [] middle = some (rs,last))
    (suffix : groups 64 [] last = some gs) :
    produced items = some ⟨as,rs,gs⟩ := by
  rw [produced,start]
  dsimp only [Bind.bind,Option.bind]
  rw [front]
  dsimp only
  rw [table]
  dsimp only
  rw [suffix]
  rfl

theorem passed (items : Program) (p : Plan) (bound : produced items = some p)
    (front : p.actions.all Action.check = true) (ready : LiteralMatrix.registered p.matrix.rows = true)
    (rest : p.matrix.groups.all Loop.valid = true) : check items = true := by
  rw [check,bound]
  exact Bool.and_eq_true_iff.mpr ⟨front,Bool.and_eq_true_iff.mpr ⟨ready,rest⟩⟩

end JsProof.Test262.StringReplaceMatrix
