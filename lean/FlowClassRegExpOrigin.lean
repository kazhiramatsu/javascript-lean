import FlowClassRegExpCall

/-! A normal object result necessarily came from fresh execution of this
    matcher. In particular, the id is valid and its first parent is the
    intrinsic array prototype, whatever the starting world. -/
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
open RegExpOperand (Operand math pi update Updated)
open StringScripts.StringFlow (operand operand_effect)
open Flow.PatternActions (builtin builtin_iff)
open RegExpSteps (ops)

def ArrayResult (h : World) (i : ObjectId) : Prop :=
  ∃ o, h.node i = some o ∧ o.prototype = some 1

theorem materialized {s n h r i t}
    (hit : RegExpCore.Materialized 1 s n h r (.normal (some i),t)) :
    ArrayResult t i := by
  cases hit with
  | found _ _ node _ => exact ⟨_,node,rfl⟩

theorem committed {p s j r h i t}
    (hit : RegExpCore.Committed ops p s j r h (.normal (some i),t)) :
    ArrayResult t i := by
  rw [RegExpCore.Committed] at hit
  cases active : p.stateful with
  | false =>
    rw [active] at hit
    exact materialized hit
  | true =>
    rw [active] at hit
    cases hit with
    | @normal b _ _ _ ok =>
      cases b
      · cases ok
      exact materialized ok

theorem origin {c input h i t}
    (hit : Invoked c .exec h input (.normal (.object i),t)) : ArrayResult t i := by
  obtain ⟨_,_,_,_,called⟩ := hit
  rw [Called] at called
  cases called with
  | @normal answer _ _ run external =>
    cases answer with
    | none => cases external
    | some id =>
      cases external
      cases run with
      | normal _ execution =>
        obtain ⟨_,access⟩ := execution
        cases access with
        | normal _ number =>
          cases number with
          | normal _ selected =>
            obtain ⟨_,_,finish⟩ := selected
            exact committed finish

theorem inherited {h i} (hit : ArrayResult h i) :
    Lineage.contains h i 1 = some true := by
  obtain ⟨o,node,parent⟩ := hit
  rw [Lineage.contains,node]
  dsimp only [Option.bind_some]
  rw [parent]
  have bound := Heap.node_lt node
  cases size : h.nodes.length with
  | zero => rw [size] at bound; exact False.elim (Nat.not_lt_zero _ bound)
  | succ => rw [Prototypes.walk,ite_eq_left rfl]

end JsProof.Test262.RegExpCursor.CursorFlow
