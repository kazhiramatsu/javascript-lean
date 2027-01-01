import FlowAsyncElementsDelivery

/-! A single VM trace opens the class, restores and enters the method,
    and drives the live queue including its assertion callback. It
    records all outcomes and the exact final class store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (File)

def program (p : File) : Code (List Turn) :=
  (classes.lift id (openClass p)).bind fun pair =>
    deliver ⟨p.expected,pair.1⟩ p.method.generator pair.2

def Trace (p : File) (history : List Turn) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done history) t)

def Execution (p : File) (last : Store) : Prop :=
  ∃ history t, Trace p history t ∧ t.heap = last

variable {p : File} {history other : List Turn} {t u : World} {last : Store}

theorem Trace.unique (a : Trace p history t) (b : Trace p other u) :
    history = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem Trace.complete (run : Trace p history t) :
    history.map Prod.fst = AsyncElements.schedule p.method.generator ∧ t.complete = true := by
  obtain ⟨_,_,_,jobs⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
  exact delivered jobs

theorem execution_iff : Execution p last ↔ p.Success last := by
  rw [← open_iff]
  constructor
  · rintro ⟨history,t,run,heap⟩
    obtain ⟨pair,w,init,jobs⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨⟨cb,r⟩,h,entry,same,rfl⟩ := (class_fits.iff id).mp init
    cases same
    cases opened entry
    exact ⟨cb,r,entry,delivery_iff.mp ⟨history,t,jobs,heap⟩⟩
  · rintro ⟨cb,r,entry,delivery⟩
    obtain ⟨history,t,jobs,heap⟩ := (delivery_iff (s := classes.put initial r.now)).mpr delivery
    exact ⟨history,t,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨(cb,r),_,class_fits.forward id entry rfl,jobs⟩),heap⟩

theorem run_iff : p.run = some last ↔ Execution p last :=
  (p.run_iff last).trans execution_iff.symm

theorem check_iff : p.check = true ↔ ∃ last, Execution p last := by
  rw [p.check_iff]
  exact ⟨fun ⟨h,ok⟩ => ⟨h,execution_iff.mpr ok⟩,
    fun ⟨h,ok⟩ => ⟨h,execution_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p last, LexedWith AsyncElements.lexAll strict effective ts ∧
    AsyncElements.read ts = some p ∧ Execution p last

theorem pass_iff {strict : Bool} {raw : String} :
    Pass strict raw ↔ AsyncElements.Pass strict raw :=
  ⟨fun ⟨ts,q,h,l,r,done⟩ => ⟨ts,q,h,l,r,execution_iff.mp done⟩,
   fun ⟨ts,q,h,l,r,done⟩ => ⟨ts,q,h,l,r,execution_iff.mpr done⟩⟩

theorem pass {src header body : String} {ts : AsyncElements.Input} {p : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncElements.lexAll body = .ok ts) (parsed : AsyncElements.read ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,run⟩ := check_iff.mp ok
  exact ⟨ts,p,h,lexedWith _ bind comment tokens strict,parsed,run⟩

theorem Pass.effects {strict : Bool} {raw : String} (ok : Pass strict raw) :
    ∃ ts p history t, LexedWith AsyncElements.lexAll strict raw ts ∧
      AsyncElements.read ts = some p ∧ Trace p history t ∧
      history.map Prod.fst = AsyncElements.schedule p.method.generator ∧ t.complete = true ∧
      AsyncElements.Receipt p.method p.expected t.heap := by
  obtain ⟨ts,q,h,lex,read,history,t,run,rfl⟩ := ok
  exact ⟨ts,q,history,t,lex,read,run,run.complete.1,run.complete.2,
    (execution_iff.mp ⟨history,t,run,rfl⟩).receipt⟩

end JsProof.Test262.AsyncElementsComposition
