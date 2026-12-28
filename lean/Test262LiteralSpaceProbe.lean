import Test262LiteralSpaceEval

/-!
A separate post-execution probe for the selected family. Start with the actual object and call the global accessor, test with the empty string, and test with x. Successful observation advances lastIndex to one. No rendering convention is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

open Objects (ObjectId)
open RegExpModifier (Query Tested observed initial)
open StringScripts (World)
open StringFlags (Realm)
open RegExpContext (Literal)

def sample : Program := ⟨⟨[120],some [103]⟩⟩

def queries : List Query := [
  .property .global true,
  .test [] false, .test [120] true]

def lastIndex (h : World) (i : ObjectId) :=
  (h.node i).bind (·.own Objects.RegExpExec.lastKey)

def advanced := Objects.Descriptor.data (GeneratorMeta.num 1) true false false

def probe : Bool := Id.run do
  let some (q,i,r) := make sample initial | return false
  let some h := RegExpModifier.tests q i r.heap queries | return false
  return decide (lastIndex h i = some advanced)

theorem accepted : probe = true := by decide +kernel

theorem inspect {i r} (original : Returns initial sample i r) :
    ∃ q h, make sample initial = some (q,i,r) ∧ Tested r.scope q i r.heap queries h ∧
      lastIndex h i = some advanced := by
  obtain ⟨q,made,entry⟩ := original.object
  have ok := accepted
  unfold probe at ok
  rw [made] at ok
  dsimp only [Id.run] at ok
  cases done : RegExpModifier.tests q i r.heap queries with
  | none => rw [done] at ok;cases ok
  | some h =>
    rw [done] at ok
    exact ⟨q,h,made,RegExpModifier.tested entry.flags done,of_decide_eq_true ok⟩

end JsProof.Test262.LiteralSpace
