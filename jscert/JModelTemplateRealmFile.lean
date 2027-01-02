import JModelTemplateInvocation
import Test262TemplateCacheRealm

/-!
Create the local array before selecting the other realm's eval. Parse
the source again, enter the foreign heap and use its own prototype and
site. The final record exposes both calls and both global snapshots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateRealmFile
open Test262 Test262.TemplateCacheRealm
open TemplateValues.Template (base)
open TemplateCache.Invoke (Code)
open IsolatedRead
open AsyncMachine (Ends)

structure Record where
  left : CallResult
  saved : Objects.Object
  literal : Code
  right : CallResult
  last : Objects.Object

def program (p : TemplateCacheRealm.Program) : Job Record :=
  (TemplateInvocation.invoke first home base p.body nilEnv).bind fun a =>
  (demand (setup a)).bind fun g =>
  (demand (code p.source)).bind fun l =>
  (TemplateInvocation.invoke (TemplateCacheRealm.enter a.world) away 7 l nilEnv).bind fun b =>
  (demand (test g a b)).bind fun out =>
  .done ⟨a,g,l,b,out⟩

theorem ran {p : TemplateCacheRealm.Program} {r : Record} :
    Ends (program p) () r () ↔
      TemplateCacheRealm.Flow p r.left r.saved r.literal r.right r.last := by
  obtain ⟨a,g,l,b,out⟩ := r
  rw [program,trace,link,TemplateInvocation.invoke_eq]
  constructor
  · intro result
    obtain ⟨firstCall,localCall,rest⟩ := GeneratorMeta.unpack result
    rw [demand_link] at rest
    obtain ⟨saved,route,rest⟩ := GeneratorMeta.unpack rest
    rw [demand_link] at rest
    obtain ⟨body,parsed,rest⟩ := GeneratorMeta.unpack rest
    rw [link,TemplateInvocation.invoke_eq] at rest
    obtain ⟨second,remote,rest⟩ := GeneratorMeta.unpack rest
    rw [demand_link] at rest
    obtain ⟨last,checked,final⟩ := GeneratorMeta.unpack rest
    rw [finish] at final
    cases final
    have left := (TemplateCache.Invoke.invoke_iff ready).mp localCall
    have live := ((TemplateCache.advance left.issued).trans (entering _).1).coherent ready
    exact ⟨left,setup_iff.mp route,parsed,(TemplateCache.Invoke.invoke_iff live).mp remote,
      test_iff.mp checked⟩
  · intro observed
    have live := ((TemplateCache.advance observed.left.issued).trans (entering _).1).coherent ready
    refine GeneratorMeta.repack ((TemplateCache.Invoke.invoke_iff ready).mpr observed.left) ?_
    rw [demand_link]
    refine GeneratorMeta.repack (setup_iff.mpr observed.route) ?_
    rw [demand_link]
    refine GeneratorMeta.repack observed.parsed ?_
    rw [link,TemplateInvocation.invoke_eq]
    refine GeneratorMeta.repack ((TemplateCache.Invoke.invoke_iff live).mpr observed.right) ?_
    rw [demand_link]
    exact GeneratorMeta.repack (test_iff.mpr observed.observation) rfl

theorem verified (strict : Bool) {p : TemplateCacheRealm.Program} {r : Record} :
    Ends (program p) () r () ↔ Verified strict p r.left r.saved r.literal r.right r.last :=
  ran.trans ⟨fun path => path.verified strict,Verified.toFlow⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TemplateCacheRealm.Pass strict src ↔
      Accepted sys s TemplateCacheRealm.lex TemplateCacheRealm.parse strict src
        (fun p => ∃ r, Ends (program p) () r ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,a,g,l,b,out,v⟩ =>
      ⟨ts,p,h,r,⟨a,g,l,b,out⟩,(verified strict).mpr v⟩,
    fun ⟨ts,p,h,r,x,v⟩ =>
      ⟨ts,p,h,r,x.left,x.saved,x.literal,x.right,x.last,(verified strict).mp v⟩⟩

end JsProof.JSCert.Registered.TemplateRealmFile
