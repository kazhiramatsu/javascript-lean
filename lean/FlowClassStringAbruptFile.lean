import FlowClassStringAbruptCatch

/-! A single machine runs setup, resolution, the abrupt method call and
    the lexical handler. No heap chosen before the throw is substituted
    for the state produced by the throwing conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAbrupt.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (Code)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap arguments arguments_iff)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (strings string_models)
open Values (Text)

def attempt (p : Program) (ms : Methods) : Code Unit :=
  (invoke p ms).bind (handler p)

theorem attempt_iff {p} {f : Frame} {t} :
    Runs machine (attempt p f.methods) f.heap () t ↔
      ∃ msg events, Thrown p.method p.call f (.primitive (.text msg)) t events ∧
        Caught p msg t := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,z,events⟩,h,run,caught⟩
    obtain ⟨msg,eq,observed,rfl⟩ := handler_iff.mp caught
    have state : z = t := final_heap run
    change v = _ at eq
    subst z v
    exact ⟨msg,events,invoke_iff.mp run,observed⟩
  rintro ⟨msg,events,failed,seen⟩
  exact ⟨_,_,invoke_iff.mpr failed,caught_iff.mpr ⟨seen,rfl⟩⟩

def program (p : Program) : Flow.Linear.Code Frame Unit :=
  (StringCoercion.ScopeFlow.setup p.declarations (site p.method) p.target).bind fun _ =>
    .read fun f => heap.embed (attempt p f.methods)

def Complete (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
    ∃ last, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) p.start)
      (Flow.VM.start (.done ()) last)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨listed,u,trace⟩
    obtain ⟨_,f,start,next⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨t,ran,_⟩ := heap.frame.mp (Runs.read_iff.mp next)
    obtain ⟨msg,events,failed,seen⟩ := (attempt_iff (f := f)).mp ran
    exact ⟨listed,f,msg,t,events,StringCoercion.ScopeFlow.setup_iff.mp start,failed,seen⟩
  rintro ⟨listed,f,msg,t,events,start,failed,seen⟩
  refine ⟨listed,⟨t,f.methods⟩,Flow.VM.execution_iff.mpr ?_⟩
  exact .bind (StringCoercion.ScopeFlow.setup_iff.mpr start)
    (.read (heap.frame.mpr ⟨t,(attempt_iff (f := f)).mpr ⟨msg,events,failed,seen⟩,rfl⟩))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringAbrupt.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringAbrupt.AbruptFlow
