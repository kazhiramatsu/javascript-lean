import JModelTemplateStream
import JModelTemplateConstruct
import Test262TemplateFlow

/-!
Observe the actual final callee and count for a chain. The cache series
passes the final frame to each identity probe. The constructor branch
uses its separate two-site allocation program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateStreamFile
open Test262 Test262.TemplateFlow
open TemplateCache (assign global)
open IsolatedRead
open AsyncMachine (Ends)

def chain (p : Chain.Program) : Job Unit :=
  (demand (Chain.entry p)).bind fun f =>
  (sub f (TemplateStream.stream Chain.machine (Chain.indexed 0 p.calls))).bind fun pair =>
  (demand (assign pair.2.vars "result" (.object pair.2.callee))).bind fun g =>
  (demand (guard (global g "callCount" = some (GeneratorMeta.num p.count)) : Option Unit)).bind
    fun _ =>
  demand (guard (global g "result" = global g "tag"))

theorem chain_eq (p : Chain.Program) : extract (chain p) = Chain.execute p := by
  rw [chain,demand_link,Chain.execute]
  refine ModuleLogic.transition rfl ?_
  intro f
  rw [link,box,TemplateStream.stream_eq]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨ids,z⟩
  rw [demand_link]
  refine ModuleLogic.transition rfl ?_
  intro g
  rw [demand_link]
  exact ModuleLogic.transition rfl (fun _ => asked _)

def cache (p : Cache.Program) : Job Unit :=
  (demand (Cache.init p.begin)).bind fun f =>
  (sub f (TemplateStream.stream Cache.machine (Cache.stream p))).bind fun pair =>
  demand (Cache.tests pair.2 p.tests)

theorem cache_eq (p : Cache.Program) : extract (cache p) = Cache.execute p := by
  rw [cache,demand_link,Cache.execute]
  refine ModuleLogic.transition rfl ?_
  intro f
  rw [link,box,TemplateStream.stream_eq]
  exact ModuleLogic.transition rfl (fun _ => asked _)

def program : TemplateFlow.Program → Job Unit
  | .chain p => chain p
  | .cache p => cache p
  | .construct p => TemplateConstruct.pair p

theorem effects {p : TemplateFlow.Program} :
    Ends (program p) () () () ↔ TemplateFlow.Effects p := by
  rw [trace]
  cases p with
  | chain => rw [program,chain_eq,Chain.execute_iff,Effects]
  | cache => rw [program,cache_eq,Cache.execute_iff,Effects]
  | construct => rw [program,TemplateConstruct.pair_eq,New.execute_iff,Effects]

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TemplateFlow.Pass strict src ↔
      Accepted sys s TemplateFlow.lex TemplateFlow.parse strict src
        (fun p => Ends (program p) () () ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateStreamFile
