import FlowKeyedExtrasActions

/-!
The key expression and callback allocation precede the WeakMap
eligibility test. A rejected key leaves the prepared heap intact and
cannot reach any logger, even one that would mutate the object table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedExtrasComposition
open Values Objects Flow.Linear KeyedExtras
open GeneratorMeta (V key guarded unpack repack)
open KeyedRequest (State Cmd)
open KeyedTable (Leaf)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {host : Host} {site : Site} {ctor : Creation}
  {fn : V} {code rest : List KeyedExtras.Action} {p : KeyedExtras.Program}
  {use : Use} {strict : Bool}


variable {a z : StoreLog} {name : String} {e : Leaf} {es restKeys : List Leaf}
  {q : Keyed.Insert.Request}

def prepare (name : String) (e : Leaf) : Code StoreLog Keyed.Insert.Request :=
  .read fun s =>
  fetch (KeyedTable.bound s.current.data name) fun i =>
  ask (KeyedRequestComposition.site s.current.data i .computed) fun point =>
  insist (decide (point.owner = .weakMap)) <|
  (isolate s.current (KeyedRequestComposition.leaf e)).bind fun (v,t) =>
    let (fn,u) := KeyedExtras.closure {s with current := t}
    .write u (.done ⟨point.owner,.computed,.object i,v,fn⟩)

theorem prepare_eq (name : String) (e : Leaf) (s : StoreLog) :
    effect (prepare name e) s = KeyedExtras.prepare name s e := by
  rw [prepare,effect,KeyedExtras.prepare]
  apply lookup_eq;intro i
  rw [ask_eq,KeyedRequestComposition.site_eq]
  apply continue_eq;intro point
  rw [Flow.Linear.test]
  apply continue_eq;intro _
  rw [Flow.Linear.sequence,isolate_eq,KeyedRequestComposition.leaf_eq]
  cases KeyedRequest.leaf s.current e <;> rfl

def noCall : KeyedInsertion.Call StoreLog := fun _ _ _ => .blocked "unexpected callback"
def silent : Logger := fun _ _ _ _ => none

theorem no_calls : KeyedInsertion.Models noCall (methods silent) := fun _ _ _ _ => rfl

def attempt (name : String) (e : Leaf) : Code StoreLog Unit :=
  (prepare name e).bind fun req =>
  (KeyedInsertion.invoke (methods silent) noCall req).bind fun result =>
    insist (decide (result.1 = .rejected .weakKey)) (.done ())

theorem attempt_eq (name : String) (e : Leaf) (a : StoreLog) :
    store (attempt name e) a = KeyedExtras.attempt name a e := by
  rw [attempt,KeyedExtras.attempt]
  apply store_on (prepare_eq ..);intro req b
  rw [store_bind,KeyedInsertion.invoke_eq no_calls]
  rw [show silent = (fun _ _ _ _ => none) from rfl]
  dsimp only
  cases Keyed.Insert.run (methods fun _ _ _ _ => none) b req with
  | none => rfl
  | some result =>
    dsimp only [Bind.bind,Option.bind,Option.map,KeyedInsertion.splitResult]
    cases decide (result.phase = .rejected .weakKey) <;> rfl

theorem attempt_iff : Trace (attempt name e) a () z ↔ Rejected name a e z := by
  rw [Trace,store_trace,attempt_eq]
  refine ⟨attempted,?_⟩
  rintro ⟨_,_,before,each⟩
  exact repack before (repack (Keyed.Insert.run_iff.mpr (each silent)) rfl)

theorem every_logger {f : Logger} {call : KeyedInsertion.Call StoreLog}
    (valid : KeyedInsertion.Models call (methods f)) (ran : Trace (attempt name e) a () z) :
    z.log = a.log ∧ ∃ request, Trace (prepare name e) a request z ∧
      Trace (KeyedInsertion.invoke (methods f) call request) z (.rejected .weakKey,.typeError) z := by
  obtain ⟨same,request,made,all⟩ := attempt_iff.mp ran
  refine ⟨same,request,?_,(KeyedInsertion.invoke_iff valid).mpr (all f)⟩
  rw [Trace,trace_iff,prepare_eq];exact made

def rejectAll (name : String) := KeyedSchedule.schedule (attempt name)

theorem reject_eq : store (rejectAll name es) a = KeyedExtras.rejectAll name a es :=
  KeyedSchedule.execute_eq (KeyedExtras.attempt name) (KeyedExtras.rejectAll name)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => attempt_eq ..)

theorem reject_iff : Trace (rejectAll name es) a () z ↔ RejectedAll name a es z := by
  refine ⟨fun ran => rejected_all (by rw [← reject_eq];exact store_trace.mp ran),?_⟩
  intro ok
  induction ok with
  | nil => exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | @more s e t es z first _ ih =>
    change Trace ((attempt name e).bind fun _ => rejectAll name es) s () z
    exact KeyedSchedule.joined.mpr ⟨(),_,attempt_iff.mpr first,ih⟩

theorem reject_append :
    Trace (rejectAll name (es ++ restKeys)) a () z ↔
      ∃ t, Trace (rejectAll name es) a () t ∧ Trace (rejectAll name restKeys) t () z :=
  KeyedSchedule.append

def invalid (i : Invalid) : Query.Op Unit :=
  (isolate {} (KeyedRequestComposition.command i.make)).bind fun (_,s) =>
  (isolate ⟨s,[]⟩ (rejectAll i.owner i.keys)).bind fun (_,z) =>
    insist z.log.isEmpty (.done ())

theorem invalid_eq (i : Invalid) : Query.eval (invalid i) = KeyedExtras.invalid i := by
  rw [invalid,Query.bind,Query.run,store_effect,KeyedRequestComposition.command_eq,
    KeyedExtras.invalid]
  cases KeyedRequest.run {} i.make with
  | none => rfl
  | some s =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [Query.bind,Query.run,store_effect,reject_eq]
    cases KeyedExtras.rejectAll i.owner ⟨s,[]⟩ i.keys with
    | none => rfl
    | some z =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      cases z.log.isEmpty <;> rfl

theorem invalid_iff {i : Invalid} : Query.eval (invalid i) = some () ↔ Disallowed i := by
  rw [invalid_eq]
  refine ⟨invalid_sound,?_⟩
  rintro ⟨_,_,made,did,eq⟩
  have ran := reject_iff.mpr did
  rw [Trace,store_trace,reject_eq] at ran
  refine repack (KeyedRequest.step_iff.mpr made) (repack ran ?_)
  rw [eq];rfl

end JsProof.Test262.KeyedExtrasComposition
