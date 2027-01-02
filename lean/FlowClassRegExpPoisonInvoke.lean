import FlowClassRegExpPoisonCall

/-! Preserve evaluation order of the assertion operand, receiver, method and
    argument expressions. Only then perform pattern and flag coercion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileCoercion.PoisonFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires Code)
open StringScripts (operations State)
open RegExpIterator (globalId)
open RegExpSetSite (Literal)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session read_iff
  build build_iff build_again heap_again)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
open RegExpCompileGuard.GuardFlow (symbolPlan symbol_iff symbol_checked)
open RegExpCursor.CursorFlow (literalFields record_effect)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

def invokePlan (s : Setup) (k : Sites) (x : Probe) : Plan Unit :=
  (RegExpRecompile.ChangeFlow.read x.goal.expected).bind fun _ =>
    (receiverPlan s k x.receiver).bind fun i =>
      (RegExpRecompile.ChangeFlow.read (method i)).bind fun _ =>
        (input s k x.pattern).bind fun p => (input s k x.flags).bind fun f =>
          callPlan i p f x.goal

theorem invoke_iff {s k x} :
    Runs machine (invokePlan s k x) m () t ↔ invoke s k m x = some t := by
  rw [invokePlan,Runs.bind_iff,invoke]
  constructor
  · rintro ⟨_,a,first,rest⟩
    obtain ⟨goal,eq⟩ := read_iff.mp first
    subst a
    obtain ⟨_,_,recv,r⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,b,method,r⟩ := Runs.bind_iff.mp r
    obtain ⟨seen,eq⟩ := read_iff.mp method
    subst b
    obtain ⟨_,c,pat,r⟩ := Runs.bind_iff.mp r
    obtain ⟨p,eq⟩ := input_iff.mp pat
    subst c
    obtain ⟨_,d,flags,call⟩ := Runs.bind_iff.mp r
    obtain ⟨f,eq⟩ := input_iff.mp flags
    subst d
    rw [ite_eq_left (checked.mpr goal),receiver_iff.mp recv]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left (checked.mpr seen),get_iff.mpr p]
    dsimp only [Option.bind_some]
    rw [get_iff.mpr f]
    exact call_iff.mp call
  intro ok
  split at ok
  next goal =>
    obtain ⟨⟨i,u⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    dsimp only at r
    split at r
    next method =>
      obtain ⟨p,pat,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨f,flag,call⟩ := Assign.bind_some_iff.mp r
      exact ⟨_,_,read_iff.mpr ⟨checked.mp goal,rfl⟩,.bind (receiver_iff.mpr recv)
        (.bind (read_iff.mpr ⟨checked.mp method,rfl⟩) (.bind
          (input_iff.mpr ⟨read pat,rfl⟩) (.bind (input_iff.mpr ⟨read flag,rfl⟩)
            (call_iff.mpr call))))⟩
    next => cases r
  next => cases ok

theorem invoke_again (eq : Same m n) {s k x} (hit : Invoked s k m x t) :
    ∃ u, Runs machine (invokePlan s k x) n () u ∧ Same t u := by
  obtain ⟨goal,_,_,_,_,ready,method,pat,flag,run⟩ := hit
  obtain ⟨_,entry,kept⟩ := receiver_again eq ready
  obtain ⟨_,call,last⟩ := call_again kept run
  rw [eq.heap] at goal
  rw [kept.heap] at method
  exact ⟨_,.bind (read_iff.mpr ⟨goal,rfl⟩) (.bind entry
    (.bind (read_iff.mpr ⟨method,rfl⟩) (.bind (input_iff.mpr ⟨transport kept pat,rfl⟩)
      (.bind (input_iff.mpr ⟨transport kept flag,rfl⟩) call)))),last⟩

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
