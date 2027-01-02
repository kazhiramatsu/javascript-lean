import JModelArrayOfRun
import JModelSeries

/-!
Execution witnesses preserve constructor and trap effects in a sequence
of calls. Rejected index zero never reaches Set(length). A normal result
has a full definition prefix and one length assignment. Destructive
verification, unlike reading the result, need not preserve its heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects Test262
open ArrayOf (Memory State Trial Builder)
open Iteration.ArrayOf (End Site Failed)
variable {p : Trial} {h t z : Memory} {out : End ArrayOf.State}

def Started (b : Builder) (h : Memory) (n : Nat) (site : Site) (i : Nat) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (gate (methods b) b.ctor n) h)
    (Flow.VM.start (.done (site,.normal i)) t)

theorem writes (ok : Run (methods p.builder) h p.builder.ctor p.values out)
    {v} (returns : out.status = .normal v) :
    out.site = .complete ∧ ∃ i site start beforeLength,
      v = .object i ∧ Started p.builder h p.values.length site i start ∧
      Installed (methods p.builder) i start 0 p.values beforeLength ∧
      Flow.VM.Trace Flow.Linear.expansion
        (Flow.VM.start ((methods p.builder).finish i p.values.length) beforeLength)
        (Flow.VM.start (.done (.normal ())) out.heap) := by
  obtain ⟨done,i,site,start,prior,eq,built,steps,finish⟩ :=
    ((run_iff (models _)).mp ok).returns returns
  exact ⟨done,i,site,start,prior,eq,(gate_iff (models _)).mpr built,
    (installed_iff (models _)).mpr steps,
    Flow.Linear.trace_iff.mpr (((models p.builder).finish ..).trans finish)⟩

theorem interrupted (ok : Run (methods p.builder) h p.builder.ctor p.values out)
    {j} (atKey : out.site = .index j) :
    ∃ site i u before x tail prior r, Started p.builder h p.values.length site i u ∧
      p.values = before ++ x :: tail ∧ j = before.length ∧
      Installed (methods p.builder) i u 0 before prior ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start ((methods p.builder).define i j x) prior)
        (Flow.VM.start (.done r) out.heap) ∧ Failed r out.status ∧
      ∀ suffix, Completed (methods p.builder) i u 0 (before ++ x :: suffix) out := by
  cases (run_iff (models _)).mp ok with
  | result start ran =>
    obtain ⟨before,x,tail,z,r,split,pos,steps,stop,abrupt,frame⟩ :=
      failed (models p.builder) ((completed_iff (models _)).mpr ran) atKey
    rw [Nat.zero_add] at pos
    exact ⟨_,_,_,_,_,_,_,_,(gate_iff (models _)).mpr start,split,pos,steps,stop,abrupt,frame⟩
  | rejected start | thrown start => cases start <;> cases atKey

theorem TrialRun.values {claims} (ok : TrialRun p h z) (forms : p.check = .values claims) :
    ∃ start i site u w, p.prepare h = some start ∧ Started p.builder start p.values.length site i u ∧
      Installed (methods p.builder) i u 0 p.values w ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start ((methods p.builder).finish i p.values.length) w)
        (Flow.VM.start (.done (.normal ())) z) ∧
      (∀ q ∈ claims, ArrayOf.observed z p.builder i q = true) ∧
      (p.builder ≠ .throwIndex → w.extra = u.extra ∧ ∀ j, j ≠ i → w.node j = u.node j) := by
  obtain ⟨start,i,site,u,w,prepared,built,steps,finish,seen⟩ :=
    ArrayOf.normal forms (trial_iff.mp ok)
  exact ⟨start,i,site,u,w,prepared,(gate_iff (models _)).mpr built,
    (installed_iff (models _)).mpr steps,
    Flow.Linear.trace_iff.mpr (((models p.builder).finish ..).trans finish),
    seen,fun ordinary => ArrayOf.no_inherited_setter ordinary steps⟩

theorem TrialRun.descriptor {n} (ok : TrialRun p h z) (forms : p.check = .descriptor n) :
    ∃ start i u, p.prepare h = some start ∧
      Run (methods p.builder) start p.builder.ctor p.values ⟨.complete,.normal (.object i),u⟩ ∧
      (∀ call, CopyScripts.Probed call u i (Assign.indexKey 0) (Iteration.ArrayFrom.index n)
        (IteratorBuild.trial n) z) ∧
      z.extra = u.extra ∧ (∀ j, j ≠ i → z.node j = u.node j) ∧
      ∃ o, z.node i = some o ∧ o.own (Assign.indexKey 0) = none := by
  obtain ⟨start,result,prepared,ran,checked⟩ := ok
  have posted := observed_iff.mp checked
  rw [forms] at posted
  cases posted with
  | success _ _ verified =>
    have frame := CopyScripts.verify_frame (name := [48]) (old := Iteration.ArrayFrom.index n)
      (trial := IteratorBuild.trial n) verified
    exact ⟨_,_,_,(prepare_effect p h).symm.trans (Flow.Linear.store_trace.mp prepared),ran,
      fun call => (ArrayOf.checked_index verified call).1,
      frame.1,frame.2.1,(ArrayOf.checked_index verified ArrayOf.call).2⟩

theorem TrialRun.caught {err} (ok : TrialRun p h z) (forms : p.check = .throws err) :
    ∃ start site status, p.prepare h = some start ∧
      Run (methods p.builder) start p.builder.ctor p.values ⟨site,status,z⟩ ∧
      ((err = .typeError ∧ status = .typeError ∧ site = .index 0) ∨
       ∃ e, err = .testError ∧ status = .throwValue (.object e) ∧
         ArrayOf.origin p.builder = some site ∧ z.extra.raised = some (site,e)) := by
  obtain ⟨start,⟨site,status,u⟩,prepared,ran,checked⟩ := ok
  have posted := observed_iff.mp checked
  rw [forms] at posted
  obtain ⟨eq,reports⟩ := posted.caught
  change u = z at eq
  subst u
  exact ⟨start,site,status,(prepare_effect p h).symm.trans (Flow.Linear.store_trace.mp prepared),
    ran,reports⟩

theorem TrialRun.proxy_throw (ok : TrialRun p h z) (builder : p.builder = .throwIndex)
    (forms : p.check = .throws .testError) :
    ∃ start site i u x tail e handler desc v, p.prepare h = some start ∧
      Started p.builder start p.values.length site i u ∧ p.values = x :: tail ∧
      u.extra.proxy = some handler ∧ i = handler.proxy ∧
      (∀ call, Get call u handler.handler (GeneratorMeta.key "defineProperty")
        (.object handler.handler) u.nodes.length (.normal (.object ArrayOf.trapId),u)) ∧
      IntrinsicOwn.fromDescriptor u IteratorBuild.Id.root (some (.fresh x)) =
        (.normal (.object desc),v) ∧
      u.node desc = none ∧
      ArrayOf.thrown (α := Unit) (.index 0) v = (.throwValue (.object e),z) ∧
      Integrity.Proxy.define (ArrayOf.trap 0 handler) u i (Assign.indexKey 0) (.full (.fresh x)) =
        some (.throwValue (.object e),z) ∧ z.extra.raised = some (.index 0,e) := by
  obtain ⟨start,phase,status,prep,run,bad⟩ := ok.caught forms
  rcases bad with ⟨eq,_⟩ | ⟨e,_,rfl,origin,recorded⟩
  · cases eq
  rw [builder] at origin
  change some (Site.index 0) = some phase at origin
  cases origin
  obtain ⟨site,i,u,before,x,tail,prior,r,built,order,pos,done,fail,abrupt,_⟩ :=
    interrupted (p := p) run (j := 0) rfl
  cases before with
  | cons => cases pos
  | nil =>
    cases (installed_iff (models _)).mp done
    rcases abrupt with ⟨_,err⟩ | ⟨_,rfl,err⟩
    · cases err
    cases err
    rw [builder] at fail
    obtain ⟨handler,desc,v,entry,which,chosen,created,fresh,thrown,defines⟩ := trapped fail
    exact ⟨start,site,i,u,x,tail,e,handler,desc,v,prep,built,order,entry,which,chosen,
      created,fresh,thrown,defines,recorded⟩

def Checked (helper : Bool) (p : ArrayOf.Program) :=
  p.helper = helper ∧ ∃ z, Ran p.calls ArrayOf.initial z

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {helper strict : Bool} {src : String} :
    ArrayOf.Pass helper strict src ↔
      Accepted sys s ArrayOf.lexAll ArrayOf.parse strict src (Checked helper) :=
  Series.file fun _ => and_congr_right fun _ => exists_congr fun _ => ran_iff.symm

end JsProof.JSCert.Registered.ArrayOfVM
