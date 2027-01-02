import FlowClassRegExpEntry
import FlowClassPrototypeReach

/-! The handler sees the thrown value in the heap at the point of
    failure. The error check resolves SyntaxError.prototype there. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCoercion.CoerceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text Datum)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate body body_effect fire fires basic basic_effect)
open StringSplitOrder (Methods)
open StringSplitOrder.OrderFlow (literal literal_iff source source_iff)

open Flow.PrototypeGraph (linked reaches)

def caught (n : Nat) : Expected → V → Code Bool
  | .string s,e => .done (decide (e = .primitive (.text s)))
  | .syntaxError,.object i => (path syntaxPath).bind fun _ => linked i syntaxPrototype n
  | _,_ => .blocked "non-object SyntaxError"

theorem caught_iff {t want e u} :
    (∃ n, Runs machine (caught n want e) t true u) ↔ Observed t want e ∧ u = t := by
  constructor
  · rintro ⟨n,hit⟩
    unfold caught at hit
    split at hit
    · obtain ⟨same,rfl⟩ := Runs.done_iff.mp hit
      cases of_decide_eq_true same
      exact ⟨.string,rfl⟩
    · obtain ⟨_,_,first,rest⟩ := Runs.bind_iff.mp hit
      obtain ⟨found,eq⟩ := (path_effect ..).run.mp first
      rw [eq] at rest
      obtain ⟨path,rfl⟩ := reaches.mp ⟨n,rest⟩
      exact ⟨.syntaxError (resolves.mp found) path,rfl⟩
    cases hit
  rintro ⟨hit,rfl⟩
  cases hit with
  | string => exact ⟨0,Runs.done_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩
  | syntaxError found path =>
    obtain ⟨n,rest⟩ := reaches.mpr ⟨path,rfl⟩
    exact ⟨n,.bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩) rest⟩

end JsProof.Test262.RegExpCoercion.CoerceFlow
