import Test262RegExpSpaceLoopRender

/-! This theorem connects an arbitrary UTF-16 input unit and
literal replacement text to exactly the same heap interpreter used
for direct calls. Neither the expected table nor a loop bound occurs
in the method semantics. All newly allocated objects remain local. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Text)
open RegExpTemplate (library text)
open RegExpSpaceClass (accepts)
open RegExpSpace (initial Query Invoked)
open RegExpReplace (Gathered render)
open RegExpSubstitution (budget Applied)
open Strings.MatchCreation (primitive)

def answer (b : Bool) (u : Nat) (t : Text) : Text :=
  if accepts b u then t else [u]

def finalHeap (b : Bool) (u : Nat) := if accepts b u then matched 0 u else entered

theorem gathered (b : Bool) (small : u < 65536) (ok : plain t = true) :
    Gathered (library (frame b)) (render (ops b) RegExpReplace.unboxed budget)
      rx [u] (.template t) [103] entered
      (.normal (text (answer b u t)),finalHeap b u) := by
  cases test : accepts b u with
  | false =>
    rw [answer,finalHeap,test]
    exact .normal (no_match small test) rfl
  | true =>
    rw [answer,finalHeap,test]
    exact .normal (single_match small test)
      (.normal (RegExpReplace.render_iff.mpr (rendered b small ok)) rfl)

theorem applied (b : Bool) (small : u < 65536) (ok : plain t = true)
    (valid : Strings.allowed t = true) :
    Applied (library (frame b)) entered (.object rx) (text [u]) (text t)
      (.normal (text (answer b u t)),finalHeap b u) := by
  have sub := Strings.coerce_iff.mp (primitive (allowed small).1 (ops b).strings entered)
  have arg := Strings.coerce_iff.mp (primitive valid (ops b).strings entered)
  have ready : RegExpReplace.Prepared (library (frame b)) entered (text t)
      (.normal (.template t),entered) := by
    rw [RegExpReplace.Prepared,ite_eq_right (by change ¬ false = true;decide)]
    exact .normal arg rfl
  have flags : RegExpFlags.Accessed (ops b).getter (library (frame b)).flagsGetter (ops b).fuel
      entered rx Strings.Protocol.flags (.normal (text [103]),entered) := RegExpFlags.access_iff.mp rfl
  have converted := Strings.coerce_iff.mp
    (primitive (s := [103]) rfl (ops b).strings entered)
  exact Outcome.Follows.normal sub (.normal ready
    (.normal flags (.normal converted (gathered b small ok))))

theorem called (b : Bool) (small : u < 65536) (ok : plain t = true)
    (valid : Strings.allowed t = true) :
    Invoked ⟨[u],b,t⟩ initial (answer b u t) (finalHeap b u) := by
  have hit := RegExpSubstitution.applied_iff.mpr (applied b small ok valid)
  apply RegExpSpace.invoked
  let q : Query := ⟨[u],b,t⟩
  have made : RegExpNameCreate.create RegExpSpaceClass.compile q.literal initial =
      some (frame b,entered) := by cases b <;> rfl
  rw [RegExpSpace.invoke]
  have read : StringTrim.locate (RegExpTemplate.site false) initial (text [u]) =
      some initial := rfl
  rw [show StringTrim.locate _ _ (text (Query.subject ⟨[u],b,t⟩)) = _ from read]
  dsimp only [Bind.bind,Option.bind]
  rw [made]
  dsimp only [Bind.bind,Option.bind]
  have sent : Strings.Protocol.run .es2025 (RegExpTemplate.protocol (frame b))
      (q.call.request (frame b)) entered =
      some (.normal (some (text (answer b u t))),finalHeap b u) :=
    congrArg (Option.map (Outcome.map some)) hit
  rw [sent];rfl

theorem frame_preserved (b : Bool) (u : Nat) (ok : initial.node j = some o) :
    (finalHeap b u).node j = some o := by
  obtain ⟨miss,hit⟩ := preserved u ok
  unfold finalHeap
  split <;> assumption

end JsProof.Test262.RegExpSpaceLoop
