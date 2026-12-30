import Test262AnnexDateObject

/-! Parsing as one millisecond after the epoch is a semantic alternative,
not a claim about any particular engine. The stored-value comparison
in the saved case is unreachable once the return check fails. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.AnnexDateObject.Witnesses

def read : Program := .get ⟨.nan,true⟩
def write : Program :=
  .saved [.integer false 1974,.integer false 0] (.numeric (.integer false 74)) true true

def missing : Host := fun _ => .invalid
def tick : Host := fun _ => .finite 1

theorem read_missing : AtHost missing read := verifiedAt rfl
theorem write_missing : AtHost missing write := verifiedAt rfl

theorem read_tick : Mismatch tick read := by
  apply wrongRead (y := .finite 70) (wanted := .nan)
  · rfl
  · rfl
  · decide

theorem write_tick : Mismatch tick write := by
  apply wrongWrite (expected := .finite 126230400000) (x := .finite 126230400001)
  · rfl
  · rfl
  · decide

#print axioms JsProof.Test262.AnnexDateObject.Witnesses.read_missing
#print axioms JsProof.Test262.AnnexDateObject.Witnesses.write_missing
#print axioms JsProof.Test262.AnnexDateObject.Witnesses.read_tick
#print axioms JsProof.Test262.AnnexDateObject.Witnesses.write_tick

end JsProof.Test262.AnnexDateObject.Witnesses
