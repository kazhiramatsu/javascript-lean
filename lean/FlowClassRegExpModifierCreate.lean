import FlowClassRegExpModifierInputs

/-! Install the original flags and perform strict Set(lastIndex, +0).
    Equality with the shortcut allocator is obtained by set_zero, not
    by substituting the final object before the write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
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
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

open Flow.Linear (Cell)
open StringFlags (create)

def initializeAt (p : Literal) (i : ObjectId) : Plan (Literal × ObjectId) :=
  (remember i p.flags).bind fun _ =>
    (heapCell.embed (assign i RegExpExec.lastKey zero)).bind fun _ => .done (p,i)

theorem write_effect (h : World) :
    effect (assign (pending h).1 RegExpExec.lastKey zero) (pending h).2 =
      some ((),(h.allocate StringFlags.literal).2) := by
  have hit : RegExpMatchReject.put (pending h).2 (pending h).1 RegExpExec.lastKey zero =
      some (h.allocate StringFlags.literal).2 :=
    assigned.mpr (RegExpConstructor.set_zero h StringFlags.prototype StringScripts.getter 2)
  rw [assign_effect,hit]
  rfl

theorem finish_effect (p : Literal) (r : Realm) :
    effect (initializeAt p (pending r.heap).1) ⟨(pending r.heap).2,r.scope⟩ =
      some ((p,(create r p.flags).1),(create r p.flags).2) := by
  rw [initializeAt,sequence]
  change effect ((heapCell.embed (assign (pending r.heap).1 RegExpExec.lastKey zero)).bind
      fun _ => .done (p,(pending r.heap).1))
    ⟨(pending r.heap).2,scopeAfter r.scope (pending r.heap).1 p.flags⟩ = _
  rw [sequence,Cell.embedded,heapCell,write_effect]
  rfl

def createPlan (s : Source) : Plan (Literal × ObjectId) :=
  .read fun r => (heapCell.embed (beginLiteral r.scope s)).bind fun a =>
    initializeAt a.1 a.2

def outcome (q : Literal × ObjectId × Realm) := ((q.1,q.2.1),q.2.2)

theorem create_effect (s r) :
    effect (createPlan s) r = (createRx r s).map outcome := by
  rw [createPlan,effect,sequence,Cell.embedded]
  change ((effect (beginLiteral r.scope s) r.heap).map
    (fun a => (a.1,heapCell.put r a.2)) >>= _) = _
  rw [begin_effect,createRx]
  cases canEnter r.heap s
  · rfl
  cases eq : compile s.x with
  | none => rfl
  | some p =>
    have flags := (decoded eq).flags
    change effect (initializeAt p (pending r.heap).1) ⟨(pending r.heap).2,r.scope⟩ =
      some ((p,(create r s.x.code).1),(create r s.x.code).2)
    rw [finish_effect,flags]

theorem create_iff {s r p i u} :
    Runs machine (createPlan s) r (p,i) u ↔ createRx r s = some (p,i,u) := by
  rw [Flow.Linear.runs_iff,create_effect]
  cases createRx r s with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    rcases pair with ⟨q,j,t⟩
    constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.RegExpModifier.ModifierFlow
