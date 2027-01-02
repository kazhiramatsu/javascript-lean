import FlowClassRegExpMember

/-! The continuation starts at the identity, code and heap returned by
    literal allocation. This includes the original lastIndex field. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCursor.CursorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect check_effect assign assign_effect assigned)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)

open RegExpArray.ArrayFlow (create_effect)

def launch (s : RegExpSyntax.Literal) (k : Context → Code Unit) : Code Unit :=
  (RegExpArray.ArrayFlow.create s).bind k

def Trace (h : World) (p : Code Unit) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p h) (Flow.VM.start (.done ()) t)

theorem launched {s h k t} :
    Trace h (launch s k) t ↔ Runs machine (k (create s h).1) (create s h).2 () t := by
  rw [Trace,Flow.Linear.trace_iff,launch,sequence,create_effect,Flow.Linear.runs_iff]
  rfl

theorem literal {s h k t} (hit : Trace h (launch s k) t) :
    ∃ c u, create s h = (c,u) ∧ h.node c.id = none ∧ u.node c.id = some StringFlags.literal ∧
      c.code = s.code ∧ Runs machine (k c) u () t := by
  have entry := allocated s h
  rw [launched] at hit
  generalize create s h = recd at entry hit ⊢
  rcases recd with ⟨c,u⟩
  exact ⟨c,u,rfl,entry.1,entry.2.1,entry.2.2,hit⟩

end JsProof.Test262.RegExpCursor.CursorFlow
