import FlowClassFactoryDispatch

/-! Evaluate the method reference and arguments before conversion. On a thrown value the event prefix ends at exactly the throwing request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch insist expectTrue Confirms)
open StringScripts (World State codec)
open StringScripts.StringFlow (V OutcomeCode)
open StringCalls (lastMethod)
open StringAbrupt (site)

open StringCoercion.ScopeFlow (arguments arguments_iff)

def call (f : Frame) (p : Program) : Flow.Linear.Code World (Strings.Trace State) :=
  (arguments (site p.method) p.call).bind fun args =>
    Flow.StringPlan.compile (strings f) f.ops (p.method.plan args.1 args.2)

theorem call_iff {f : Frame} {p out t} :
    Runs machine (call f p) f.scope.heap out t ↔
      ∃ r vs h, StringCoercion.Ready (site p.method) f.scope.heap p.call r vs h ∧
        Strings.Executes f.ops h (p.method.plan r vs) out ∧ out.heap = t := by
  rw [call,Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,vs⟩,h,first,run⟩
    exact ⟨r,vs,h,arguments_iff.mp first,(Flow.StringPlan.run_iff (string_models f)).mp run⟩
  rintro ⟨r,vs,h,first,run,eq⟩
  exact ⟨(r,vs),h,arguments_iff.mpr first,
    (Flow.StringPlan.run_iff (string_models f)).mpr ⟨run,eq⟩⟩

theorem interrupted {f : Frame} {p v z events t}
    (start : Prepared p.build p.initial f)
    (hit : Runs machine (call f p) f.scope.heap ⟨.throwValue v,z,events⟩ t) :
    z = t ∧ ∃ (i : ObjectId) (vs : List V) (h : World) (A : Type) (req : Strings.Request A)
      (u : World) (prior : List Strings.Event),
      f.scope.heap.extra.read p.build.instanceName = some (.object i) ∧
      StringCoercion.Ready (site p.method) f.scope.heap p.call (.object i) vs h ∧
      Strings.Threw f.ops v h (p.method.plan (.object i) vs).ignoreAnswer events z ∧
      req.Evaluated f.ops u (.throwValue v,z) ∧ events = prior ++ [req.record (.throwValue v)] := by
  obtain ⟨r,vs,h,ready,ran,eq⟩ := call_iff.mp hit
  obtain ⟨i,read,rfl⟩ := receiver (p := p) start ready
  have fail := ran.threw rfl
  obtain ⟨A,req,u,prior,last⟩ := fail.last
  exact ⟨eq,i,vs,h,A,req,u,prior,read,ready,fail.ignore,last⟩

end JsProof.Test262.StringFactory.FactoryFlow
