import JModelArrayPrimitiveOrder
import FlowSeries

/-!
Run the whole list, replacing only the trial-local world at each
boundary. The comparison always sees the heap returned by the operation,
including a caught exception. Splitting the trace recovers that very
same heap and the remaining trials.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayPrimitiveVM
open Objects Test262 ArrayPrimitive
open Flow.Linear (Code machine insist)
open ArrayLengthVM (Run run_iff)
open Test262.GeneratorMeta (V)
variable {m : Methods} {h t : Memory} {x : Trial} {xs ys : List Trial}
  {claim : Claim} {status : Objects.Completion V}

def observe (c : Claim) (r : Objects.Completion V) : Code Memory Unit :=
  .read fun h => insist (observed c (r,h)) (.done ())

theorem observe_iff : Flow.Runs machine (observe claim status) h () t ↔
    Observed claim (status,h) ∧ h = t := by
  rw [observe,Flow.Runs.read_iff,← observed_iff,insist]
  cases observed claim (status,h) with
  | true =>
    rw [ite_eq_left rfl,Flow.Runs.done_iff,and_iff_right rfl,and_iff_right rfl]
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

def trial (x : Trial) : Code Memory Unit :=
  .write (initial x.methods) ((step x.methods x.action).bind (observe x.claim))

theorem trial_iff : Flow.Runs machine (trial x) h () t ↔
    ∃ r, Run (step x.methods x.action) (initial x.methods) (r,t) ∧ Observed x.claim (r,t) := by
  rw [trial,Flow.Runs.write_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,body,seen⟩
    obtain ⟨valid,rfl⟩ := observe_iff.mp seen
    exact ⟨r,Flow.VM.execution_iff.mpr body,valid⟩
  · rintro ⟨r,body,seen⟩
    exact ⟨r,_,Flow.VM.execution_iff.mp body,observe_iff.mpr ⟨seen,rfl⟩⟩

def Trace (xs : List Trial) (h t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile trial xs) h)
    (Flow.VM.start (.done ()) t)

theorem trial_cons : Trace (x :: xs) h t ↔
    ∃ u, Flow.Runs machine (trial x) h () u ∧ Trace xs u t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
  exact exists_congr fun _ => and_congr Iff.rfl Flow.VM.execution_iff.symm

theorem at_trial : Trace (xs ++ x :: ys) h t ↔ ∃ u r z,
    Trace xs h u ∧ Run (step x.methods x.action) (initial x.methods) (r,z) ∧
    Observed x.claim (r,z) ∧ Trace ys z t := by
  rw [Trace,Flow.Series.trace_append]
  constructor
  · rintro ⟨u,before,rest⟩
    obtain ⟨z,one,more⟩ := trial_cons.mp rest
    obtain ⟨r,ran,ok⟩ := trial_iff.mp one
    exact ⟨u,r,z,before,ran,ok,more⟩
  · rintro ⟨u,r,z,before,ran,ok,more⟩
    exact ⟨u,before,trial_cons.mpr ⟨z,trial_iff.mpr ⟨r,ran,ok⟩,more⟩⟩

theorem trials : (∃ t, Trace xs h t) ↔ ∀ x ∈ xs, Trial.Valid x := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ _ mem => (nomatch mem),fun _ => ⟨h,Flow.VM.execution_iff.mpr .done⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨t,ok⟩ a mem
      obtain ⟨u,head,tail⟩ := trial_cons.mp ok
      cases mem with
      | head =>
        obtain ⟨r,ran,seen⟩ := trial_iff.mp head
        exact ⟨_,step_iff.mp ran,seen⟩
      | tail _ m => exact ih.mp ⟨t,tail⟩ a m
    · intro all
      obtain ⟨⟨r,u⟩,head,seen⟩ := all x (.head _)
      obtain ⟨t,tail⟩ := (ih (h:=u)).mpr (fun _ m => all _ (.tail _ m))
      exact ⟨t,trial_cons.mpr ⟨u,trial_iff.mpr ⟨r,step_iff.mpr head,seen⟩,tail⟩⟩

theorem data_read {a : Operation} {name : Values.Text} {d : Values.Datum} {skip : Option Values.Text}
    (ran : Trace (xs ++ ⟨m,a,.observed name d skip⟩ :: ys) h t) :
    ∃ u v z, Trace xs h u ∧ Run (step m a) (initial m) (.normal v,z) ∧
      (∀ call, ArrayLengthVM.Read call z receiver (.string name) (.object receiver) 1
        (.normal (.primitive d),z)) ∧ Trace ys z t := by
  obtain ⟨u,r,z,early,one,seen,more⟩ := at_trial.mp ran
  cases seen with
  | read valid =>
    exact ⟨u,_,z,early,one,fun call => ArrayLengthVM.read_iff.mpr (own_read valid call),more⟩

theorem modes (ran : Trace (xs ++ ⟨m,.assignLength,claim⟩ :: ys) h t) :
    ∃ r z, (∀ strict, Run (ArrayLengthVM.invoke (ops m) receiver (.assign strict rhs))
      (initial m) (r,z)) ∧ Observed claim (r,z) ∧ Trace ys z t := by
  obtain ⟨_,r,z,_,one,seen,more⟩ := at_trial.mp ran
  have done : Assigned m (r,z) := step_iff.mp one
  exact ⟨r,z,fun strict => ArrayLengthVM.invoked_iff.mpr (done.each_mode strict),seen,more⟩

theorem two_conversions (ran : Run (step m .assignLength) (initial m) (.normal rhs,t)) :
    ∃ a u b v, Run (asNumber m) (initial m) (.normal a,u) ∧
      Run (asNumber m) u (.normal b,v) ∧ Arrays.SetLength.compare a b = true := by
  have done : Assigned m (.normal rhs,t) := step_iff.mp ran
  obtain ⟨a,u,b,v,first,second,eq⟩ := done.both
  exact ⟨a,u,b,v,number_iff.mpr first,number_iff.mpr second,eq⟩

def Checked (helper : Bool) (p : ArrayPrimitive.Program) :=
  (helper = false ∧ p.trials.isEmpty = false) ∧ ∃ t, Trace p.trials ⟨[],[]⟩ t

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {helper strict : Bool} {src : String} :
    ArrayPrimitive.Pass helper strict src ↔
      Accepted sys s ArrayPrimitive.lexAll ArrayPrimitive.parse strict src (Checked helper) :=
  Series.file fun _ => and_congr Iff.rfl trials.symm

end JsProof.JSCert.Registered.ArrayPrimitiveVM
