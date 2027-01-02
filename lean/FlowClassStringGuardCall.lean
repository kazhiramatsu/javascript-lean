import FlowClassStringGuardArguments

/-! The abrupt completion is accepted only if every possible continuation is bypassed. The terminal realm retains the literal allocations and branding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGuard.GuardFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms Cell)
open StringScripts (World)
open StringScripts.StringFlow (V Code fire fires)
open StringRegExp (Realm)
open PrimitiveHome (key)

open Strings.Require (receiver supplied Immediate)

def guardReceiver (vs : List V) : CallCode Unit :=
  expectTrue (Strings.nullish (receiver vs))

theorem guard_iff {r t vs} (m : Method) :
    Runs machine (guardReceiver vs) r () t ↔ Rejects m r.heap vs ∧ t = r := by
  rw [guardReceiver,(Confirms.test ..).run]
  constructor
  · rintro ⟨bad,rfl⟩
    have stopped : Immediate t.heap vs := Strings.Require.immediate_iff.mpr bad
    exact ⟨⟨stopped,fun p _ ops ed => Strings.Require.protocol stopped ops ed p⟩,rfl⟩
  exact fun ⟨bad,last⟩ => ⟨Strings.Require.immediate_iff.mp bad.1,last⟩

theorem embedded {r t m} :
    Runs machine (heap.embed (resolve m)) r () t ↔ Methods m r.heap ∧ t = r := by
  rw [Cell.frame]
  constructor
  · rintro ⟨s,start,last⟩
    obtain ⟨valid,rfl⟩ := resolve_iff.mp start
    exact ⟨valid,last.symm⟩
  exact fun ⟨ready,eq⟩ => ⟨_,resolve_iff.mpr ⟨ready,rfl⟩,eq.symm⟩

def invoke (m : Method) (xs : List Arg) : CallCode Unit :=
  (heap.embed (resolve m)).bind fun _ => (Flow.Events.compile argument xs).bind guardReceiver

theorem invoke_iff {r t m xs} :
    Runs machine (invoke m xs) r () t ↔
      Methods m r.heap ∧ ∃ vs, Evaluated r xs vs t ∧ Rejects m t.heap vs := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨_,s,read,next⟩
    obtain ⟨found,rfl⟩ := embedded.mp read
    obtain ⟨vs,u,done,check⟩ := Runs.bind_iff.mp next
    obtain ⟨stop,rfl⟩ := (guard_iff m).mp check
    exact ⟨found,vs,evaluated_iff.mp done,stop⟩
  rintro ⟨found,vs,done,stop⟩
  exact ⟨_,_,embedded.mpr ⟨found,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,evaluated_iff.mpr done,(guard_iff m).mpr ⟨stop,rfl⟩⟩⟩

end JsProof.Test262.StringGuard.GuardFlow
