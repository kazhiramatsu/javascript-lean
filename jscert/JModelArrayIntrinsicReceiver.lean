import JModelArrayIntrinsicRealm
import JModelArrayIntrinsicProxy

/-!
Compute the receiver after the callee has been selected. In the live
case the switch and proxy are read from their distinct bindings.
A proxy over a fresh Date keeps a separate identity from its target.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V flag)
open Test262.ObjectTag (World ordinary lookup)
open Test262.ObjectTag.TagFlow (Code create create_effect expression evaluated build built
  freshObject proxy proxy_effect)
open Test262.ArrayIntrinsic (Property)
open Flow.Linear (machine effect sequence insist)
open Flow (Runs)
open ArrayJoin (joinKey)
variable {h t : World} {a : ArrayIntrinsic.Source} {v : V}

def property : Property → Code V
  | .primitive d => .done (.primitive d)
  | .symbol => build false .symbol none
  | .fresh => create ordinary

theorem property_effect (p h) : effect (property p) h = Property.eval h p := by
  cases p with
  | symbol => exact built false .symbol none h
  | _ => rfl

def receiver : ArrayIntrinsic.Source → Code V
  | .literal p => (property p).bind fun v => create (ordinary.put joinKey (.fresh v))
  | .tagged s => create (ordinary.put Tagging.tagKey (.fresh (.primitive (.text s))))
  | .empty => expression .blank
  | .arguments => expression .arguments
  | .json => expression .json
  | .managed => .read fun h =>
    insist (decide (ObjectTag.lookup h "revokeOnGet" = some (flag false) ∨
      ObjectTag.lookup h "revokeOnGet" = some (flag true))) (expression (.slot "proxy"))
  | .proxy true => expression (.proxy (.function .arrow))
  | .proxy false =>
    (freshObject .date).bind fun
      | .object i => proxy i false none
      | _ => .blocked "Date did not allocate a target"
  | .construct .date => freshObject .date
  | .construct n => build true n none

theorem receiver_effect (a h) : effect (receiver a) h = ArrayIntrinsic.receiver h a := by
  cases a with
  | literal p =>
    rw [receiver,sequence,property_effect,ArrayIntrinsic.receiver]
    cases Property.eval h p with
    | none => rfl
    | some entry => cases entry; rfl
  | managed =>
    rw [receiver,effect,Flow.Linear.test,ArrayIntrinsic.receiver,evaluated]
  | construct n =>
    by_cases date : n = .date
    · cases date; rfl
    · rw [receiver,ArrayIntrinsic.receiver,built] <;> exact date
  | proxy enabled =>
    cases enabled with
    | true => exact evaluated (.proxy (.function .arrow)) h
    | false => exact proxy_effect h.nodes.length false none (ObjectTag.fresh h .date).2
  | tagged => rfl
  | empty => exact evaluated .blank h
  | arguments => exact evaluated .arguments h
  | json => exact evaluated .json h

theorem receiver_iff :
    Runs machine (receiver a) h v t ↔ ArrayIntrinsic.receiver h a = some (v,t) := by
  rw [Flow.Linear.runs_iff,receiver_effect]

theorem managed : Runs machine (receiver .managed) h v t ↔
    (∃ b, ObjectTag.lookup h "revokeOnGet" = some (flag b)) ∧
      ObjectTag.lookup h "proxy" = some v ∧ h = t := by
  rw [receiver_iff,ArrayIntrinsic.receiver]
  constructor
  · intro ok
    obtain ⟨_,guard,rest⟩ := GeneratorMeta.unpack ok
    rw [ObjectTag.evaluate] at rest
    obtain ⟨_,read,last⟩ := GeneratorMeta.unpack rest
    cases last
    refine ⟨?_,read,rfl⟩
    rcases of_decide_eq_true (GeneratorMeta.guarded guard) with off|on
    · exact ⟨false,off⟩
    · exact ⟨true,on⟩
  · rintro ⟨⟨b,bound⟩,read,rfl⟩
    have armed : ObjectTag.lookup h "revokeOnGet" = some (flag false) ∨
        ObjectTag.lookup h "revokeOnGet" = some (flag true) := by
      cases b with
      | true => exact .inr bound
      | false => exact .inl bound
    rw [decide_eq_true armed,ObjectTag.evaluate,read]
    rfl

end JsProof.JSCert.Registered.ArrayIntrinsicVM
