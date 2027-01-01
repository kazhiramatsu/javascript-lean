import FlowClassLiteralExpression
import FlowClassRetarget
import FlowDescriptorsVerify

/-! The verification helper receives the same nodes in a scratch
    descriptor store. Its writes are committed back to the literal
    store only after observing the final deletion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def probe (i : ObjectId) (k : Text) (d : Descriptor) (e : Expected) :
    Flow.Linear.Code DescriptorScripts.Store Unit :=
  Flow.RequestFree.embed (Descriptors.present i (.string k) d e.fields false)

theorem probe_effect (i k d e h) :
    effect (probe i k d e) h =
      (DescriptorScripts.verifyPresent h i (.string k) d e.fields false).map receipt := by
  apply Flow.Linear.to_effect
  intro t
  exact Flow.RequestFree.runs_iff.trans
    (Descriptors.present_matches (sys := Flow.plain Empty.elim) i (.string k) d e.fields false)

def verify (helper : Bool) (x : String) (k : Text) (e : Expected) : Code Unit :=
  insist helper <| (receiverOf x).bind fun i =>
  .read fun h => fetch (h.node i) fun o =>
  insist (o.prototype == some root) <|
  fetch (o.own (.string k)) fun d =>
  insist (e.matchesKind d) <|
  (isolate (project h) (probe i k d e)).bind fun a =>
  fetch (a.2.node i) fun n =>
  insist (decide (n.own (.string k) = none)) <|
  .write ⟨a.2.nodes,h.extra⟩ (.done ())

theorem verified (helper x k e h) :
    effect (verify helper x k e) h = (verifyAt helper h x k e).map receipt := by
  rw [verify,verifyAt]
  apply allow
  intro _
  apply after (receiver_effect x h)
  intro i
  rw [effect]
  apply found
  intro o
  apply allow
  intro _
  apply found
  intro d
  apply allow
  intro _
  rw [sequence,Flow.Linear.isolate_eq,probe_effect]
  cases DescriptorScripts.verifyPresent (project h) i (.string k) d e.fields false with
  | none => rfl
  | some t =>
    dsimp only [receipt,Option.map_some,Option.bind_eq_bind,Option.bind_some]
    apply found
    intro n
    apply given
    exact fun _ => rfl

def own (direct : Bool) (x : String) (k : Text) : Code Unit :=
  (receiverOf x).bind fun i =>
  .read fun h => fetch (h.node i) fun o =>
  let test := insist (o.own (.string k)).isSome (.done () : Code Unit)
  if direct then
    insist (decide (o.own (key "hasOwnProperty") = none)) <|
    insist (decide (o.prototype = some root)) <|
    (isolate h (read i (unitCodes "hasOwnProperty"))).bind fun a =>
      insist (a.1 == .object ownId) test
  else test

theorem owned (direct x k h) :
    effect (own direct x k) h = (owner h direct x k).map receipt := by
  rw [own,owner]
  apply after (receiver_effect x h)
  intro i
  rw [effect]
  apply found
  intro o
  cases direct with
  | false =>
    cases (o.own (.string k)).isSome <;> rfl
  | true =>
    dsimp only [ite_true]
    apply given
    intro _
    apply given
    intro _
    rw [sequence,Flow.Linear.isolate_eq,accessed]
    cases readAt h i (unitCodes "hasOwnProperty") with
    | none => rfl
    | some a =>
      dsimp only [Option.any,Option.bind_eq_bind,Option.bind_some,Option.map_some]
      apply allow
      intro _
      apply allow
      exact fun _ => rfl

end JsProof.Test262.ObjectLiteral.LiteralFlow
