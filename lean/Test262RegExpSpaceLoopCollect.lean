import Test262RegExpSpaceLoopExec

/-! The global collector resets lastIndex before searching and
gets entry zero after each successful match. Nonempty matches never
execute the additional AdvanceStringIndex branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open RegExpTemplate (library text)
open RegExpSpaceClass (accepts)
open RegExpMatches (request)
open RegExpReplace (Scanned Collected)
open Strings.MatchCreation (primitive)

def seek (u : Nat) := request rx [u] [103]

theorem reset (b : Bool) :
    RegExpQuery.Written (ops b) entered rx RegExpQuery.zero (.normal (),entered) :=
  RegExpQuery.strict_iff.mp rfl

theorem nonempty (b : Bool) (small : u < 65536) :
    RegExpExec.Finished (ops b) (seek u) (some idx) (matched 1 u)
      (.normal (some idx),matched 1 u) := by
  have read : RegExpExec.Read (ops b) (matched 1 u) idx RegExpExec.zeroKey
      (.normal (text [u]),matched 1 u) := RegExpExec.read_iff.mp rfl
  have converted := Strings.coerce_iff.mp
    (primitive (allowed small).1 (ops b).strings (matched 1 u))
  exact .repeated rfl (.normal read (.normal converted (.nonempty (by intro eq;cases eq))))

theorem no_match (small : u < 65536) (miss : accepts b u = false) :
    Scanned (ops b) (seek u) 3 entered (.normal [],entered) := by
  have collected : Collected (ops b) (seek u) 3 entered (.normal [],entered) :=
    RegExpReplace.loop_iff.mp (RegExpReplace.miss (first_miss small miss))
  change Outcome.Follows _ _ _
  exact .normal (reset b) collected

theorem single_match (small : u < 65536) (hit : accepts b u = true) :
    Scanned (ops b) (seek u) 3 entered (.normal [idx],matched 0 u) := by
  have step : RegExpReplace.Step (ops b) (seek u) ⟨entered,[]⟩ .again ⟨matched 1 u,[idx]⟩ :=
    ⟨_,.active (.normal (first_hit small hit) (nonempty b small)),rfl⟩
  have collected : Collected (ops b) (seek u) 3 entered (.normal [idx],matched 0 u) :=
    ⟨_,⟨matched 0 u,[idx]⟩,.next step
      (.stop ⟨_,.active (.normal (final_miss b small) .absent),rfl⟩),rfl⟩
  change Outcome.Follows _ _ _
  exact .normal (reset b) collected

end JsProof.Test262.RegExpSpaceLoop
