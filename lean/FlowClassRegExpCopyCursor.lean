import FlowClassRegExpCloneScope

/-! A materialized result is appended after the cursor update.
    Both operations leave every previously allocated object at a
    different identity unchanged, even across unsuccessful matches. -/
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

open Values (Number)
open RegExpExec (lastKey)
open RegExpSteps (ops)

def cursor (n : Number) : Object :=
  StringScripts.proto StringFlags.prototype
    [(lastKey,.data (.primitive (.number n)) true false false)]

def Active (h : World) (i : ObjectId) := ∃ n, h.node i = some (cursor n)

theorem active_entry {r s p i u} (entry : Entered r s p i u) : Active u.heap i :=
  ⟨.posZero,entry.receiver⟩

theorem read {h : World} {i n} (node : h.node i = some (cursor n)) :
    get ops.getter h i lastKey (.object i) ops.fuel =
      some (.normal (.primitive (.number n)),h) := by
  change get _ _ _ _ _ 3 = _
  rw [Objects.get,search,node]
  rfl

theorem wrote {h : World} {i n} (node : h.node i = some (cursor n)) (k) :
    RegExpCore.write ops i k h = some (.normal true,h.setNode i (cursor (.ofNat k))) := by
  change Objects.set _ _ _ _ _ _ 3 = _
  rw [Objects.set,search,node]
  change writeData h lastKey (.primitive (.number (.ofNat k))) (.object i) = _
  rw [writeData,node]
  rfl

def Frame (h t : World) (i : ObjectId) :=
  Active t i ∧ ∀ k o, k ≠ i → h.node k = some o → t.node k = some o

theorem materialized {h t : World} {i s captures result out} (current : Active h i)
    (got : RegExpCore.materialize 1 s captures result h = (out,t)) : Frame h t i := by
  cases result with
  | none =>
    cases got
    exact ⟨current,fun _ _ _ old => old⟩
  | some =>
    cases got
    obtain ⟨n,node⟩ := current
    exact ⟨⟨n,Heap.allocate_preserves node _⟩,fun _ _ _ old => Heap.allocate_preserves old _⟩

theorem committed {h t i s p result out} (current : Active h i)
    (got : RegExpCore.commit ops p s i result h = some (.normal out,t)) : Frame h t i := by
  rw [RegExpCore.commit] at got
  cases stat : p.stateful with
  | false =>
    rw [stat] at got
    exact materialized current (Option.some.inj got)
  | true =>
    obtain ⟨n,node⟩ := current
    rw [stat,wrote node] at got
    have next := Heap.node_setNode node (cursor (.ofNat (RegExpCore.last result)))
    obtain ⟨active,others⟩ := materialized ⟨_,next⟩ (Option.some.inj got)
    refine ⟨active,fun k o ne old => others k o ne ?_⟩
    rw [Heap.node_setNode_other _ ne,old]

end JsProof.Test262.RegExpCopy.CopyFlow
