import FlowClassRegExpCopyCursor

/-! The prototype carrying @@match is untouched by every sequence
    of tests and flag probes on the new copy. The full frame also
    protects the old receiver and its previous lastIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open RegExpSteps (ops)
open RegExpModifier (Tested Observed)
open Objects.RegExpContext (Rule)

theorem matched {p : Rule} {h i a t s} (current : Active h i)
    (ran : Objects.RegExpContext.Executed ops p h i s (.normal a,t)) : Frame h t i := by
  have hit := Objects.RegExpContext.run_iff.mpr ran
  obtain ⟨n,node⟩ := current
  rw [Objects.RegExpContext.run,ran.1,read node] at hit
  have done : RegExpCore.commit ops p.header s i (p.search s n) h = some (.normal a,t) := hit
  exact committed ⟨n,node⟩ done

theorem observed {scope p i h q t} (current : Active h i)
    (ran : Observed scope p i h q t) : Frame h t i := by
  cases ran with
  | test hit _ =>
    obtain ⟨s,u,text,_,exec⟩ := hit.entered
    have same := Strings.coerce_iff.mpr text
    change (ops.strings.codec.asText _).map (fun c => (c,h)) = some (.normal s,u) at same
    obtain ⟨_,_,eq⟩ := Assign.map_some same
    cases eq
    exact matched current exec
  | property => exact ⟨current,fun _ _ _ was => was⟩

theorem tested_frame {scope p i h qs t} (current : Active h i)
    (rows : Tested scope p i h qs t) : Frame h t i := by
  induction rows with
  | done => exact ⟨current,fun _ _ _ was => was⟩
  | next step _ ih =>
    obtain ⟨more,first⟩ := observed current step
    obtain ⟨last,second⟩ := ih more
    exact ⟨last,fun k o diff old => second k o diff (first k o diff old)⟩

theorem retained {r x a qs t} (copy : Cloned r x a)
    (rows : Tested a.final.scope a.second a.j a.final.heap qs t) :
    t.node a.i = some StringFlags.literal :=
  (tested_frame (active_entry copy.target) rows).2 _ _ copy.apart copy.earlier

theorem Native.tested {r x a qs t} (mark : Native r.heap) (copy : Cloned r x a)
    (rows : Tested a.final.scope a.second a.j a.final.heap qs t) : Native t := by
  obtain ⟨o,node,field⟩ := mark.next copy.source
  have apart : StringFlags.prototype ≠ a.j := by
    intro eq
    rw [eq,copy.target.fresh] at node
    cases node
  exact ⟨o,(tested_frame (active_entry copy.target) rows).2 _ _ apart
    (copy.target.frame _ _ node),field⟩

end JsProof.Test262.RegExpCopy.CopyFlow
