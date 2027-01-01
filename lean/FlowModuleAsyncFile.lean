import FlowModuleAsyncCode
import FlowModuleAsyncDelivery

/-! The complete VM returns the boundary world just before settlement.
Expression waits retain their original bound. The final drain ranges
over all finite derivations, matching the source-level success relation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

def program (p : Body) (fuel : Nat) : Task World :=
  insist p.valid ((compile p).bind fun
    | .rejected _ => .blocked "abrupt module exit"
    | .fulfilled _ => .read fun before => (finish fuel).bind fun _ => .done before)

def Trace (p : Body) (before last : World) :=
  ∃ fuel, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p fuel) (ModuleAsync.initial (p.collect {})))
    (Flow.VM.start (.done before) last)

variable {p : Body} {s t u v : World}

theorem trace_iff :
    Trace p s t ↔ p.valid = true ∧
      (∃ x, Segment p (ModuleAsync.initial (p.collect {})) (.fulfilled x) s) ∧ Delivery s t := by
  constructor
  · rintro ⟨fuel,run⟩
    rw [Flow.VM.execution_iff,program] at run
    cases ok : p.valid with
    | false => rw [ok] at run; cases run
    | true =>
      rw [ok] at run
      obtain ⟨r,before,body,complete⟩ := Flow.Runs.bind_iff.mp run
      cases r with
      | rejected => cases complete
      | fulfilled x =>
        obtain ⟨⟨⟩,_,jobs,done⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp complete)
        cases done
        exact ⟨rfl,⟨x,Flow.VM.execution_iff.mpr body⟩,fuel,Flow.VM.execution_iff.mpr jobs⟩
  · rintro ⟨ok,⟨x,body⟩,fuel,delivery⟩
    refine ⟨fuel,Flow.VM.execution_iff.mpr ?_⟩
    rw [program,ok]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp body,
      .read (Flow.Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp delivery,.done⟩)⟩

theorem success_iff : Trace p s t ↔ ModuleAsync.Success p s t := by
  rw [trace_iff,delivery_iff]
  constructor
  · rintro ⟨valid,⟨x,body⟩,jobs,host⟩
    exact ⟨valid,⟨x,segment_iff.mp body⟩,jobs,host⟩
  · rintro ⟨valid,⟨x,body⟩,jobs,host⟩
    exact ⟨valid,⟨x,segment_iff.mpr body⟩,jobs,host⟩

theorem Trace.unique (a : Trace p s t) (b : Trace p u v) : s = u ∧ t = v :=
  (success_iff.mp a).unique (success_iff.mp b)

theorem Trace.completion (h : Trace p s t) :
    ∃ w n, store release s = some w ∧
      w.engine.queue = s.engine.queue ++ [(.moduleDone,normal)] ∧
      Path w n none t ∧ ModuleAsync.Accepted t ∧
      ∀ fuel, store (finish fuel) s = some t ↔ n ≤ fuel := by
  obtain ⟨_,_,releasedJobs,ok⟩ := success_iff.mp h
  obtain ⟨slot,fresh,w,done,queued,run⟩ := releasedJobs
  have ready := released.mpr ⟨slot,fresh,done⟩
  obtain ⟨n,path⟩ := Flow.Linear.Until.trace_iff.mp (turns_iff.mpr run)
  refine ⟨w,n,ready,queued,path,ok,?_⟩
  intro fuel
  rw [finish_iff,← cost path fuel]
  constructor
  · rintro ⟨y,hit,steps,_⟩
    cases Option.some.inj (ready.symm.trans hit)
    exact steps
  · intro steps; exact ⟨w,ready,steps,ok⟩

def Pass (source : String) : Prop :=
  ∃ header body ts p before last,
    source = header ++ body ∧ headerOK header = true ∧ ModuleAsync.lexAll body = .ok ts ∧
    ModuleAsync.Read.Scanned false (bytes body) ts ∧ ModuleAsync.parse ts = some p ∧
    Trace p before last

theorem pass_iff {source : String} : Pass source ↔ ModuleAsync.Pass source := by
  constructor
  · rintro ⟨header,body,ts,p,before,last,bind,comment,lex,scan,read,ok⟩
    exact ⟨header,body,ts,p,before,last,bind,comment,lex,scan,read,success_iff.mp ok⟩
  · rintro ⟨header,body,ts,p,before,last,bind,comment,lex,scan,read,ok⟩
    exact ⟨header,body,ts,p,before,last,bind,comment,lex,scan,read,success_iff.mpr ok⟩

theorem pass {source header body : String} {ts : ModuleAsync.Tokens} {p : Body}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : ModuleAsync.lexAll body = .ok ts) (parsed : ModuleAsync.parse ts = some p)
    (evaluation : ModuleAsync.check p = true) : Pass source :=
  pass_iff.mpr (ModuleAsync.pass bind comment lex parsed evaluation)

end JsProof.Test262.ModuleAsyncComposition
