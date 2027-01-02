import JModelProxyRevokeTransition
import JModelPipeline
import Test262ProxyRevoke

/-! Preserve the outer lexical and syntactic evidence and the
independent scan of the cooked inner Script. A call in a non-strict
foreign body produces a TypeError from the foreign realm. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyRevocation
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward.Revocation (Store State release revoke)
open Flow (Runs)
open Flow.Linear (effect sequence runs_iff expansion)
open ProxyTransit (V named)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert innerId targetId handlerId resultId otherId)
open Test262.GeneratorMeta (key unpack repack)
open Test262.ProxyRevoke
variable {h t : Store} {i : ObjectId} {v : V} {k : String}
abbrev Script := Test262.ProxyRevoke.Program

structure Viewed (p : Script) : Prop where
  outer : (stack true p.body).head? = some ⟨.other,false⟩
  globalThis : thisForName (foreign p.body) = .object Home.other.global
  stays : tail (foreign p.body) = false
  proxy : Loaded fresh resultId "proxy" (.object innerId)
  revoker : Loaded fresh resultId "revoke" (.object otherId)
  invoked : p.body.revoked = true
  live : Stage (Attempt 2 innerId .undef []) fresh .undef fresh
  intermediate : (release fresh).extra.retained = none ∧
    (release fresh).extra.slot = .live targetId handlerId
  cleared : Released fresh post
  dead : machine.links post innerId = .revoked
  stopped : Runs Flow.Linear.machine (ProxyTransit.route machine.links (named "apply") 2 innerId)
      post .typeError post
  failed : Runs Flow.Linear.machine (Attempt 2 innerId .undef [])
    (if p.body.revoked then post else fresh) .typeError post
  combined : Runs Flow.Linear.machine access fresh .typeError post
  thrown : Same post (foreign p.body).realm p.source.expected
  expected : p.source.expected = .other
  distinct : ¬ Same post (foreign p.body).realm .caller

theorem viewed (p : Script) : Observed p ↔ Viewed p := by
  constructor
  · intro ok
    refine ⟨ok.outer,ok.thisValue,ok.noTailTransfer,loaded.mpr ok.fromRecord.1,
      loaded.mpr ok.fromRecord.2,ok.acquired,stage.mpr (call_iff.mpr before),⟨rfl,rfl⟩,
      release_iff.mpr ok.released.1,ok.released.2,
      (no_callee ok.released.2 1 .undef []).1,call_iff.mpr ok.failed,order,
      same.mpr ok.thrown,((post_error _ _).mp ok.thrown).symm,?_⟩
    intro bad
    exact Bool.noConfusion (ok.distinct.symm.trans (same.mp bad))
  · intro ok
    exact ⟨ok.outer,ok.globalThis,ok.stays,⟨loaded.mp ok.proxy,loaded.mp ok.revoker⟩,
      ok.invoked,⟨release_iff.mp ok.cleared,ok.dead⟩,call_iff.mp ok.failed,
      same.mp ok.thrown,Bool.eq_false_iff.mpr (fun eq => ok.distinct (same.mpr eq))⟩

def ForeignScript (s : Test262.ProxyRevoke.Source) :=
  ∃ body ts, Test262.AnnexConflict.Recovered (Test262.AnnexEval.concat [s.cooked]) ts ∧
    inner ts = some (body,[]) ∧ Viewed ⟨s,body⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {initial : W}
    {src : String} {strict : Bool} :
    Test262.ProxyRevoke.Pass strict src ↔ strict = true ∧
      Accepted sys initial lexAll source strict src ForeignScript := by
  rw [accepted_iff]
  constructor
  · rintro ⟨mode,ts,⟨s,b⟩,lex,⟨outer,tokens,scan,parsed⟩,ok⟩
    exact ⟨mode,ts,s,lex,outer,b,tokens,scan,parsed,(viewed _).mp ok⟩
  · rintro ⟨mode,ts,s,lex,outer,b,tokens,scan,parsed,ok⟩
    exact ⟨mode,ts,⟨s,b⟩,lex,⟨outer,tokens,scan,parsed⟩,(viewed _).mpr ok⟩

end JsProof.JSCert.Registered.ProxyRevocation
