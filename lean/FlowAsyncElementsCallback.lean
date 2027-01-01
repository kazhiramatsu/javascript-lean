import FlowAsyncElementsEnter
import FlowAsyncElementsPrivateList

/-! Close the inspection callback over the actual environment or private
    method table created by class evaluation. Callback execution occurs
    in the heap at the inspection job, rather than at class creation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

inductive Callback where
  | regular (steps : List WithProperties.Step)
  | fields (env : Fields.Env) (checks : List Fields.Check)
  | methods (table : PrivateGenerator.Table) (checks : List PrivateGenerator.Check)

def Callback.action : Callback → AsyncElements.Assertions
  | .regular steps => fun h => WithProperties.execute (applyCode 12) h steps
  | .fields env cs => AsyncElements.checkFields env cs
  | .methods table cs => AsyncElements.checkPrivate table cs

def Callback.code : Callback → ProgramStep Unit
  | .regular steps => sequence steps
  | .fields env cs => (collect (observe true env) cs).bind fun _ => .done ()
  | .methods table cs => (collect (privateCheck true table) cs).bind fun _ => .done ()

theorem callback_iff (cb : Callback) (h : Store) : Updates cb.code h (cb.action h) := by
  cases cb with
  | regular xs => exact sequence_iff
  | fields env cs => exact fields_callback env cs
  | methods table cs => exact private_callback table cs

structure Signal where
  expected : Datum
  callback : Callback

def Signal.act (sig : Signal) := AsyncElements.inspect sig.expected sig.callback.action

def setup : AsyncElements.File → ProgramStep Callback
  | .regular p =>
      Flow.ObjectEffect.normal (declaration 12 p.subject) fun _ =>
        (sequence (p.method.setup.take 1)).bind fun _ => .done (.regular p.assertions)
  | .extended p =>
      match p.body with
      | .fields s cs => (subject s).bind fun env => .done (.fields env cs)
      | .privateGenerators s cs => (prepare s).bind fun table => .done (.methods table cs)

theorem setup_iff {p : AsyncElements.File} {last : Store} :
    (∃ cb made, Runs machine (setup p) empty cb made ∧
      p.method.Trace (applyCode 12) made p.expected cb.action last) ↔ p.Success last := by
  cases p with
  | regular q =>
    constructor
    · rintro ⟨cb,made,init,trace⟩
      obtain ⟨⟨⟩,declared,create,tail⟩ := Flow.ObjectEffect.normal_iff.mp init
      obtain ⟨⟨⟩,after,first,done⟩ := Runs.bind_iff.mp tail
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
      exact ⟨declared,_,(declaration_iff _ _).mp create,sequence_iff.mp first,trace⟩
    · rintro ⟨declared,made,first,second,trace⟩
      exact ⟨.regular q.assertions,made,Flow.ObjectEffect.normal_iff.mpr
        ⟨(),_,(declaration_iff _ _).mpr first,Runs.bind_iff.mpr
          ⟨(),made,sequence_iff.mpr second,.done⟩⟩,trace⟩
  | extended q =>
    rw [setup,AsyncElements.File.Success,AsyncElements.Rich.Success]
    cases shape : q.body with
    | fields s cs =>
      constructor
      · rintro ⟨cb,made,init,trace⟩
        obtain ⟨env,h,start,done⟩ := Runs.bind_iff.mp init
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
        exact ⟨env,_,(subject_exact _).mp start,trace⟩
      · rintro ⟨env,h,start,trace⟩
        exact ⟨.fields env cs,h,Runs.bind_iff.mpr ⟨env,h,(subject_exact _).mpr start,.done⟩,trace⟩
    | privateGenerators s cs =>
      constructor
      · rintro ⟨cb,made,init,trace⟩
        obtain ⟨table,h,start,done⟩ := Runs.bind_iff.mp init
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
        exact ⟨⟨table,_⟩,prepare_exact.mp start,trace⟩
      · rintro ⟨⟨table,h⟩,start,trace⟩
        exact ⟨.methods table cs,h,Runs.bind_iff.mpr ⟨table,h,prepare_exact.mpr start,.done⟩,trace⟩

def openClass (p : AsyncElements.File) : ProgramStep (Callback × AsyncElements.Return) :=
  (setup p).bind fun cb => (before p.method).bind fun r => .done (cb,r)

theorem open_iff {p : AsyncElements.File} {last : Store} :
    (∃ cb r, Runs machine (openClass p) empty (cb,r) r.now ∧
      AsyncElements.Delivery (Signal.mk p.expected cb).act p.method.generator
        r.value r.now r.whenReady last) ↔ p.Success last := by
  rw [← setup_iff]
  constructor
  · rintro ⟨cb,r,run,delivery⟩
    obtain ⟨cb',made,init,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨r',t,entered,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨same,rfl⟩ := Runs.done_iff.mp done
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨seen,restored,first,recovery,call,_⟩ := before_iff.mp entered
    exact ⟨_,made,init,seen,restored,_,first,recovery,call,delivery⟩
  · rintro ⟨cb,made,init,seen,restored,r,first,recovery,call,delivery⟩
    exact ⟨cb,r,Runs.bind_iff.mpr ⟨cb,made,init,Runs.bind_iff.mpr
      ⟨r,r.now,before_iff.mpr ⟨seen,restored,first,recovery,call,rfl⟩,.done⟩⟩,delivery⟩

theorem opened {p : AsyncElements.File} {cb : Callback} {r : AsyncElements.Return}
    {t : Store} (run : Runs machine (openClass p) empty (cb,r) t) : t = r.now := by
  obtain ⟨_,_,_,rest⟩ := Runs.bind_iff.mp run
  obtain ⟨_,_,entered,done⟩ := Runs.bind_iff.mp rest
  obtain ⟨same,rfl⟩ := Runs.done_iff.mp done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  obtain ⟨_,_,_,_,_,eq⟩ := before_iff.mp entered
  exact eq

end JsProof.Test262.AsyncElementsComposition
