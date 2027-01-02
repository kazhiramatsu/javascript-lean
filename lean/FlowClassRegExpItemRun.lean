import FlowClassRegExpItemOrigin

/-! The VM's returned object identity comes from the matched capture
    array or from the global accumulator. The classifier is a consequence
    of that execution and a successful heap lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpItems.ItemFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)

def produce (p : Program) : Code ObjectId :=
  (RegExpArray.ArrayFlow.create p.source).bind fun c =>
  (setup c.id p.setup).bind fun _ =>
  (RegExpMatch.AccessFlow.path (path c)).bind fun _ =>
  (invoke c p).bind fun
  | .normal (.object j) => (existsAt j).bind fun _ => .done j
  | _ => .blocked "expected a normal object result"

theorem result_iff {p j t} :
    Runs machine (produce p) initial j t ↔ Returned p j t := by
  rw [produce,Runs.bind_iff]
  have created : ∀ c h, Runs machine (RegExpArray.ArrayFlow.create p.source) initial c h ↔
      start p = (c,h) := by
    intro c h
    rw [Flow.Linear.runs_iff,RegExpArray.ArrayFlow.create_effect]
    exact Option.some.injEq .. |>.to_iff
  constructor
  · rintro ⟨c,h,create,next⟩
    obtain ⟨_,u,setup,rest⟩ := Runs.bind_iff.mp next
    obtain ⟨_,v,access,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨found,same⟩ := (path_effect ..).run.mp access
    subst v
    have first := setup_iff.mp setup
    have allocated := (created ..).mp create
    have clear := native (p := p) (h := u)
    rw [allocated] at clear
    obtain ⟨out,w,hit,observed⟩ := Runs.bind_iff.mp rest
    rcases out with (_|id|_)|_|_ <;> dsimp only at observed <;> try solve | cases observed
    obtain ⟨_,z,existsNode,done⟩ := Runs.bind_iff.mp observed
    obtain ⟨left,right⟩ := Runs.done_iff.mp done
    subst j t
    obtain ⟨presentHere,unchanged⟩ := (exists_effect ..).run.mp existsNode
    subst z
    have ordinary := intrinsic (clear first) hit
    have born := (RegExpArrayResult.success ordinary).2
    rw [Returned,allocated]
    cases lookup : w.node id with
    | none => rw [lookup] at presentHere; cases presentHere
    | some o =>
      exact ⟨u,first,resolves.mp found,invoked.mp hit,RegExpArrayResult.classify born lookup⟩
  intro ok
  unfold Returned at ok
  generalize eq : start p = pair at ok
  obtain ⟨c,h⟩ := pair
  obtain ⟨u,prep,access,called,classified⟩ := ok
  exact ⟨c,h,(created ..).mpr eq,.bind (setup_iff.mpr prep)
    (.bind ((path_effect ..).run.mpr ⟨resolves.mpr access,rfl⟩)
      (.bind (invoked.mpr called)
        (.bind ((exists_effect ..).run.mpr ⟨present classified,rfl⟩) .done)))⟩

theorem item_origin {p j t} (shown : Returned p j t) :
    RegExpArrayResult.Origin 1 j t ∧ RegExpArrayResult.Classified 1 j t := by
  have clear := @native p
  unfold Returned at shown
  generalize pair : start p = q at shown clear
  obtain ⟨c,h⟩ := q
  obtain ⟨u,first,_,hit,made⟩ := shown
  exact ⟨(RegExpArrayResult.success (intrinsic (clear first) (invoked.mpr hit))).2,made⟩

end JsProof.Test262.RegExpItems.ItemFlow
