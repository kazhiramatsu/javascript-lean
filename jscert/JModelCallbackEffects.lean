import JModelCallbackPost
import JModelArraySegment
import Test262ArrayEffects

/-!
Interpret each command in the selected callback in its own frame.
The answer expression runs only after the final command, on the heap
that it left. Relate every call site, including its exact list position,
to both the frame execution and the surrounding array traversal.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.CallbackEffects
open Test262 CallbackSegment
open Test262.ArrayEffects
open IteratorCells (Memory)
open Objects.ArrayCallback (Event Trail)
variable {p : ArrayEffects.Program} {h u : Memory}
  {fn : Objects.ArrayCallback.Invocation} {tr : Trail IteratorCells.State}

def command (ordinary : Bool) (f : ArrayEffects.Frame) (c : ArrayEffects.Command) :=
  ArraySegment.update (fun h => ArrayEffects.step ordinary f h c)
    (fun h => Did ordinary f h c) (fun hit => did hit)

theorem command_run {ordinary f xs} :
    (ArraySegment.series (command ordinary f) xs).run h = ArrayEffects.execute ordinary f h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    change (ArrayEffects.step ordinary f h c >>=
      (ArraySegment.series (command ordinary f) cs).run) = _
    rw [ArrayEffects.execute]
    cases ArrayEffects.step ordinary f h c with
    | none => rfl
    | some _ => exact ih

def commands (p : ArrayEffects.Program) (fn : Objects.ArrayCallback.Invocation) :=
  ArraySegment.series (command p.input.ordinaryCall ⟨p.fn.params,fn⟩) p.fn.body

def closure : Flow.Callback.Entry.Body IteratorCells.State ArrayEffects.Program :=
  fun p fn =>
    if fn.callback = .object IteratorCells.Id.mapFn then
      (commands p fn).code.bind fun _ =>
        .action (fun z => (ArrayEffects.answer ⟨p.fn.params,fn⟩ z p.fn.answer).map
          fun v => (.normal v,z)) "unsupported return expression"
    else .blocked "unrecognized callback"

theorem closure_ok (p : ArrayEffects.Program) :
    Flow.Callback.Entry.Implements closure p (ops p) := by
  intro fn h
  change Flow.Linear.effect (closure p fn) h = ArrayEffects.invoke p h fn
  unfold closure ArrayEffects.invoke
  split
  · next same =>
    rw [Flow.Linear.sequence,(commands p fn).agrees,commands,command_run,decide_eq_true same]
    dsimp only [Option.bind,Bind.bind]
    cases ArrayEffects.execute p.input.ordinaryCall ⟨p.fn.params,fn⟩ h p.fn.body with
    | none => rfl
    | some z =>
      dsimp only [Option.map]
      rw [Flow.Linear.action]
      cases ArrayEffects.answer ⟨p.fn.params,fn⟩ z p.fn.answer <;> rfl
  · next different => rw [decide_eq_false different]; rfl

def Entered (p : ArrayEffects.Program) (h : Memory) (tr : Trail IteratorCells.State) :=
  ∀ xs ev ys fn, tr.events = xs ++ ev :: ys → ev.call = some fn →
    ∃ site : Site (ops p) h p.request tr xs ev ys,
    ∃ v before result finish,
      site.loop.probe site.live ev.index = some (.normal (some v),before) ∧
      site.loop.callFor site.state ev.index v = some fn ∧
      ArraySegment.Trace (commands p fn) before finish ∧
      Called p before fn (result,finish) ∧
      Objects.Outcome.bind (result,finish)
        (fun w k => site.loop.result k site.state ev.index v w) =
        some (site.turn.result,site.turn.heap)

theorem visited (run : Bounded (ops p) h p.request 32 tr) : Entered p h tr := by
  intro xs ev ys fn eq sent
  obtain ⟨site⟩ := run.whole.at_event eq
  obtain ⟨v,before,result,finish,read,args,call,_,used⟩ := site.invoked sent
  refine ⟨site,v,before,result,finish,read,args,?_,invoked call,used⟩
  obtain ⟨_,_,tail⟩ := GeneratorMeta.unpack (show ArrayEffects.invoke p before fn = _ from call)
  obtain ⟨_,ran,tail⟩ := GeneratorMeta.unpack tail
  obtain ⟨_,_,same⟩ := GeneratorMeta.unpack tail
  cases same
  rw [ArraySegment.trace_iff,commands,command_run]
  exact ran

def Checked (p : ArrayEffects.Program) (tr : Trail IteratorCells.State) :=
  ∃ h, p.setup = some h ∧
    (∀ log, Flow.VM.Trace (Flow.Callback.Entry.machine closure).expand
      (Flow.VM.start (Flow.Callback.Entry.invoke p (ops p) p.request 32) ⟨h,log⟩)
      (Flow.VM.start (.done tr.result) (after tr log))) ∧ Entered p h tr ∧ Observed p tr

theorem checked_iff : Checked p tr ↔ Complete p tr := by
  constructor
  · rintro ⟨h,seed,run,_,seen⟩
    obtain ⟨exec,cap⟩ := bounded_iff.mp ((with_closure (closure_ok p)).mpr run)
    exact ⟨h,seed,exec,cap,seen⟩
  · rintro ⟨h,seed,exec,cap,seen⟩
    have run := bounded_iff.mpr ⟨exec,cap⟩
    exact ⟨h,seed,(with_closure (closure_ok p)).mp run,visited run,seen⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => helper = false ∧ ∃ tr, Checked p tr) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => checked_iff.symm

end JsProof.JSCert.Registered.CallbackEffects
