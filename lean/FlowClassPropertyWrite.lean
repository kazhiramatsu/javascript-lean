import FlowClassPropertyAccess

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PropertyFlow
open Values Objects WithProperties ClassFlow
open Flow (Plan Runs)


def put (i : ObjectId) (k : Key) (v : Datum) : ProgramStep Unit :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
    Objects.set hostile h i k (.primitive v) (.object i) 1) Flow.ObjectEffect.require

def write (r : Reference) (v : Datum) : ProgramStep Unit :=
  atKey r fun i k =>
  (put i k v).bind fun _ =>
  (load i k (fun _ => 1)).bind fun observed =>
  Flow.ObjectEffect.require (Properties.same observed (.primitive v))

variable {s t : Store} {i : ObjectId} {k : Key} {v : Datum}

theorem put_iff :
    Runs machine (put i k v) s () t ↔
      t.extra = s.extra ∧
        ∀ f, Objects.Set f s i k (.primitive v) (.object i) 1 (.normal true,t) := by
  rw [put,Flow.ObjectEffect.normal_iff,← set_ordinary]
  constructor
  · rintro ⟨b,u,step,ok⟩
    obtain ⟨rfl,rfl⟩ := Flow.ObjectEffect.require_iff.mp ok
    exact Runs.action_iff.mp step
  · exact fun ok => ⟨true,t,Runs.action_iff.mpr ok,.done⟩

theorem write_iff {r : Reference} :
    Runs machine (write r v) s () t ↔ r.Writes v s t := by
  rw [write,at_key]
  constructor
  · rintro ⟨i,k,base,key,run⟩
    obtain ⟨_,u,first,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨same,sets⟩ := put_iff.mp first
    obtain ⟨w,z,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,gets⟩ := load_iff.mp second
    obtain ⟨eq,rfl⟩ := Flow.ObjectEffect.require_iff.mp last
    cases (Properties.same_iff w (.primitive v)).mp eq
    exact ⟨i,k,base,key,same,fun f => ⟨sets f,gets f⟩⟩
  · rintro ⟨i,k,base,key,same,both⟩
    refine ⟨i,k,base,key,Runs.bind_iff.mpr
      ⟨(),t,put_iff.mpr ⟨same,fun f => (both f).1⟩,?_⟩⟩
    exact Runs.bind_iff.mpr ⟨.primitive v,t,load_iff.mpr ⟨rfl,fun f => (both f).2⟩,
      Flow.ObjectEffect.require_iff.mpr ⟨(Properties.same_iff _ _).mpr rfl,rfl⟩⟩

end JsProof.Test262.Classes.PropertyFlow
