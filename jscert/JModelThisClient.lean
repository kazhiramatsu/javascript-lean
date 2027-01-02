import JModelThisEntry
import FlowLinearIsolate

/-!
Read the reference at the call site before binding this in the callee.
The return expression uses the callee's receiver. The harness gets the
returned value and the heap after receiver allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ThisClient
open Test262 Test262.ThisForward
open DescriptorScripts (Store V)
open Flow.Linear (Code)
open AsyncMachine (Ends observe)
variable {strict : Bool} {h t : Store} {site : Site} {x : V}
  {p : ThisForward.Program} {out : ResultFrame}

def caller (strict : Bool) (site : Site) : Code Store V :=
  match site.mode strict with
  | none => .done root
  | some m => ThisEntry.receive m .undef

theorem caller_iff :
    Ends (caller strict site) h x t ↔ site.self strict = x ∧ h = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff]
  have actual : Flow.Linear.effect (caller strict site) h = origin strict site h := by
    rw [caller,origin]
    cases site.mode strict with
    | none => rfl
    | some m => exact Flow.CallbackReceiver.bind_eq ..
  rw [actual,entered,Option.some.injEq,Prod.mk.injEq]

def report (s : ThisForward.Scope) (probe : Probe) (a b c d : V) : Code Store ResultFrame :=
  (observe fun _ => ThisForward.compare s d probe).bind fun ok =>
    Flow.Linear.insist ok (.read fun heap => .done ⟨a,b,c,d,heap⟩)

theorem report_iff {s : ThisForward.Scope} {probe : Probe} {a b c d : V} :
    Ends (report s probe a b c d) h out t ↔
      accepts s d probe ∧ (⟨a,b,c,d,h⟩ : ResultFrame) = out ∧ h = t := by
  rw [report,AsyncMachine.bind,← compare_iff]
  constructor
  · rintro ⟨ok,u,read,rest⟩
    obtain ⟨found,rfl⟩ := AsyncMachine.observe_iff.mp read
    obtain ⟨rfl,done⟩ := AsyncMachine.checked.mp rest
    exact ⟨found,Flow.Runs.done_iff.mp (Flow.Runs.read_iff.mp (AsyncMachine.relation.mp done))⟩
  · rintro ⟨good,rfl,rfl⟩
    exact ⟨true,h,AsyncMachine.observe_iff.mpr ⟨good,rfl⟩,
      AsyncMachine.checked.mpr ⟨rfl,AsyncMachine.relation.mpr (Flow.Runs.read_iff.mpr .done)⟩⟩

def evaluate (strict : Bool) (p : ThisForward.Program) : Code Store ResultFrame :=
  let s := setup p.seed
  (caller strict p.site).bind fun a =>
    (observe fun _ => supplied s a p.request).bind fun b =>
      (ThisEntry.receive (p.effective strict) b).bind fun c =>
        (observe fun _ => p.code.eval s c).bind fun d => report s p.probe a b c d

theorem evaluate_iff :
    Ends (evaluate strict p) (setup p.seed).heap out t ↔
      ThisForward.Runs strict p out ∧ out.heap = t := by
  rw [evaluate,AsyncMachine.bind]
  constructor
  · rintro ⟨a,u,one,tail⟩
    obtain ⟨rfl,rfl⟩ := caller_iff.mp one
    obtain ⟨b,v,read,tail⟩ := AsyncMachine.bind.mp tail
    obtain ⟨arg,rfl⟩ := AsyncMachine.observe_iff.mp read
    obtain ⟨c,w,hit,tail⟩ := (ThisEntry.resume p.request.method).mp tail
    obtain ⟨d,z,returned,tail⟩ := AsyncMachine.bind.mp tail
    obtain ⟨value,rfl⟩ := AsyncMachine.observe_iff.mp returned
    obtain ⟨checked,rfl,rfl⟩ := report_iff.mp tail
    exact ⟨⟨rfl,arg,ThisEntry.route_iff.mp hit,value,checked⟩,rfl⟩
  · rintro ⟨run,rfl⟩
    refine ⟨_,_,caller_iff.mpr ⟨run.wrapper,rfl⟩,AsyncMachine.bind.mpr
      ⟨_,_,AsyncMachine.observe_iff.mpr ⟨run.argument,rfl⟩,
      (ThisEntry.resume p.request.method).mpr ⟨_,_,ThisEntry.route_iff.mpr run.bound,
      AsyncMachine.bind.mpr ⟨_,_,AsyncMachine.observe_iff.mpr ⟨run.evaluated,rfl⟩,
        report_iff.mpr ⟨run.checked,?_,rfl⟩⟩⟩⟩⟩
    cases out
    rfl

def inRealm (strict : Bool) (p : ThisForward.Program) {W : Type} :
    Code W (ResultFrame × Store) :=
  Flow.Linear.isolate (setup p.seed).heap (evaluate strict p)

theorem across {W A : Type} {w v : W} {a : A} {k : ResultFrame × Store → Code W A} :
    Ends ((inRealm strict p).bind k) w a v ↔
    ∃ out, ThisForward.Runs strict p out ∧ Ends (k (out,out.heap)) w a v := by
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨⟨result,heap⟩,u,hit,tail⟩
    obtain ⟨inside,rfl⟩ := Flow.Linear.isolate_trace.mp hit
    obtain ⟨run,rfl⟩ := evaluate_iff.mp inside
    exact ⟨result,run,tail⟩
  · rintro ⟨result,run,tail⟩
    exact ⟨_,w,Flow.Linear.isolate_trace.mpr ⟨evaluate_iff.mpr ⟨run,rfl⟩,rfl⟩,tail⟩

def Result (strict : Bool) (p : ThisForward.Program) :=
  ∃ out, Ends (evaluate strict p) (setup p.seed).heap out out.heap ∧
    (∀ method, ThisEntry.Route (p.effective strict) (setup p.seed).heap out.supplied
      out.receiver out.heap method) ∧
    (p.effective strict = true → out.receiver = out.supplied ∧ out.heap = (setup p.seed).heap) ∧
    (p.effective strict = false → out.supplied = .undef ∨ out.supplied = .primitive .null →
      out.receiver = root ∧ out.heap = (setup p.seed).heap) ∧
    (∀ i, out.supplied = .object i → out.receiver = .object i ∧ out.heap = (setup p.seed).heap)

theorem result_iff : Result strict p ↔ ∃ out, ThisForward.Runs strict p out := by
  constructor
  · rintro ⟨last,done,_⟩
    exact ⟨last,(evaluate_iff.mp done).1⟩
  · rintro ⟨last,run⟩
    exact ⟨last,evaluate_iff.mpr ⟨run,rfl⟩,fun _ => ThisEntry.route_iff.mpr run.bound,
      run.exact_frame,run.substituted,fun _ => run.preserved⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    ThisForward.Pass strict src ↔ Accepted sys w ThisForward.lex ThisForward.parse
      strict src (Result strict) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,last,lex,read,run⟩
    exact ⟨ts,p,lex,read,result_iff.mpr ⟨last,run⟩⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    obtain ⟨out,run⟩ := result_iff.mp ok
    exact ⟨ts,p,out,lex,read,run⟩

end JsProof.JSCert.Registered.ThisClient
