import Test262EmojiSetsRead

/-! Script replay for a fixed Unicode edition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.EmojiSets
open RegExp.Emoji

def Pass (e : Edition) (strict : Bool) (effective : String) : Prop :=
  ∃ header p, headerOK header = true ∧
    effective = script strict (header ++ Program.source p) ∧ Returns e p

theorem pass {raw header source : String} {e : Edition} {s : Snapshot e}
    (bind : raw = header ++ source) (comment : headerOK header = true)
    (spelled : source = s.source) (valid : s.check = true) :
    ∀ strict, Pass e strict (script strict raw) := by
  obtain ⟨p,value,ran⟩ := completed s valid
  intro strict
  refine ⟨header,p,comment,?_,ran⟩
  rw [bind,spelled,value]

end JsProof.Test262.EmojiSets
