import FlowClassRegExpSharedStart

/-! Resolve the symbol path and the method on the newly allocated RegExp. Borrowed invocations instead resolve the intrinsic and call before evaluating the receiver expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpArray.ArrayFlow (create create_effect)
open StringCast (Registry Frame Fields)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open Values (Text)

def receiver (k : Kind) (slot : Slot) : Target → Code (Option Instance × V)
  | .literal pat =>
    (create pat).bind fun c =>
    (path (k.path c.id)).bind fun _ => .done (some ⟨c,pat.flags⟩,.object c.id)
  | .borrowed op =>
    (path k.loan).bind fun _ =>
    (operand slot op).bind fun v => .done (none,v)

theorem receiver_iff {k slot target h src v t} :
    Runs machine (receiver k slot target) h (src,v) t ↔ Prepared k slot h target src v t := by
  constructor
  · intro run
    cases target with
    | literal pat =>
      obtain ⟨c,u,made,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp rest
      cases done
      have eq := Flow.Linear.runs_iff.mp made
      rw [create_effect,Option.some.injEq] at eq
      obtain ⟨ok,last⟩ := (path_effect _ _).run.mp read
      subst u
      exact .literal eq (resolves.mp ok)
    | borrowed op =>
      obtain ⟨_,u,read,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨ok,eq⟩ := (path_effect _ _).run.mp read
      subst u
      obtain ⟨_,_,evaluated,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨valid,same⟩ := operand_iff.mp evaluated
      subst t
      exact .borrowed (resolves.mp ok) valid
  intro prepared
  cases prepared with
  | literal eq hit =>
    refine Runs.bind_iff.mpr ⟨_,_,Flow.Linear.runs_iff.mpr ?_,
      Runs.bind_iff.mpr ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr hit,rfl⟩,.done⟩⟩
    rw [create_effect,eq]
  | borrowed found evaluated =>
    exact Runs.bind_iff.mpr ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr found,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,operand_iff.mpr ⟨evaluated,rfl⟩,.done⟩⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
