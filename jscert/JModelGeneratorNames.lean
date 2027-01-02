import JModelGeneratorLog

/-!
Install the Script property on the correct side of function creation.
Enable parameter closures before entering the body and body closures
after entry. Every subsequent check sees prior successful mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CaptureCell
open Flow.Linear AsyncMachine Test262
open GeneratorMeta (V key)
open GeneratorCapture.Names (World Plan initial create store construct prepare runBody Checks)

def introduce (x : String) (v : V) (before : Bool) : Code World Unit :=
  let put := AsyncMachine.modify fun h => store h v
  let fn := emit fun h => ((),create h x)
  if before then put.bind fun _ => fn else fn.bind fun _ => put

theorem introduced (x : String) (v : V) (before : Bool) {t : World} :
    Ends (introduce x v before) (initial (key x)) () t ↔ construct x v before = some t := by
  cases before with
  | false =>
    rw [relation,runs_iff,introduce,ite_eq_right (by decide),
      sequence,emit_effect,Option.bind_eq_bind,Option.bind_some]
    exact (relation.trans runs_iff).symm.trans modify_iff
  | true =>
    rw [introduce,ite_eq_left rfl,AsyncMachine.bind,construct,ite_eq_left rfl]
    constructor
    · rintro ⟨⟨⟩,_,write,fn⟩
      rw [modify_iff.mp write]
      rw [relation,runs_iff,emit_effect] at fn
      cases fn
      rfl
    · intro h
      obtain ⟨_,write,h⟩ := GeneratorMeta.unpack h
      cases h
      exact ⟨(),_,modify_iff.mpr write,trace_iff.mpr rfl⟩

def start (p : Plan) : Code World Unit :=
  (introduce p.identifier (.primitive (.text p.outside)) p.withParameters).bind fun _ =>
    emit fun h => ((),{h with extra:={h.extra with parameters:=p.withParameters}})

theorem started {p : Plan} {h : World} :
    Ends (start p) (initial (key p.identifier)) () h ↔ prepare p = some h := by
  rw [start,AsyncMachine.bind,prepare]
  constructor
  · rintro ⟨⟨⟩,_,fn,params⟩
    rw [(introduced ..).mp fn]
    rw [relation,runs_iff,emit_effect] at params
    cases params; rfl
  · intro h
    obtain ⟨_,fn,h⟩ := GeneratorMeta.unpack h
    cases h
    exact ⟨(),_,(introduced ..).mpr fn,trace_iff.mpr rfl⟩

def session (strict : Bool) (p : Plan) : Code World (List Event) :=
  (start p).bind fun _ =>
  (GeneratorInvocation.invoke p.generator runBody).bind fun _ => script strict p.actions

theorem stages {p : Plan} {strict : Bool} {u : World} {es : List Event} :
    Ends (session strict p) (initial (key p.identifier)) es u ↔
    ∃ h t, prepare p = some h ∧ GeneratorEnter.Ran runBody h p.generator t ∧
      Ends (script strict p.actions) t es u := by
  rw [session,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,init,more⟩
    obtain ⟨⟨⟩,_,invoke,run⟩ := AsyncMachine.bind.mp more
    exact ⟨_,_,started.mp init,GeneratorInvocation.invoked.mp invoke,run⟩
  · rintro ⟨_,_,init,invoke,run⟩
    exact ⟨(),_,started.mpr init,AsyncMachine.bind.mpr
      ⟨(),_,GeneratorInvocation.invoked.mpr invoke,run⟩⟩

theorem checks {p : Plan} {strict : Bool} :
    (∃ es u, Ends (session strict p) (initial (key p.identifier)) es u) ↔ Checks strict p := by
  constructor
  · rintro ⟨_,_,success⟩
    obtain ⟨_,_,before,run,after⟩ := stages.mp success
    obtain ⟨withParams,disabled⟩ := GeneratorCapture.Names.prepared before
    have did := GeneratorInvocation.result.mp (GeneratorInvocation.invoked.mpr run)
    obtain ⟨enabled,held,cell⟩ := GeneratorCapture.Names.entered did
    exact ⟨_,_,_,before,withParams,disabled,run,enabled,held,cell,walked.mp ⟨_,after⟩⟩
  · rintro ⟨_,_,_,before,_,_,run,_,_,_,after⟩
    obtain ⟨_,success⟩ := walked.mpr after
    exact ⟨_,_,stages.mpr ⟨_,_,before,run,success⟩⟩

end JsProof.JSCert.Registered.CaptureCell
