import FlowClassStringMemberSeries
import Test262StringVisit

/-! Each function identity is allocated before its data property is installed. Once the write succeeds, record the captured binding and body under that exact identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

abbrev Task := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get f := f.heap
  put f h := ⟨h,f.methods⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem allocate_iff {h o i t} :
    Runs machine (allocate o) h i t ↔ h.allocate o = (i,t) := by
  rw [Flow.Linear.runs_iff]
  exact ⟨Option.some.inj,congrArg some⟩

def field (mode : Strings.Member.Mode) (i : ObjectId) (m : Field) : Task Unit :=
  (heap.embed (allocate {})).bind fun fn =>
  (heap.embed (Flow.MemberWrite.put fire i m.key (.object fn) mode)).bind fun _ =>
    .read fun f => .write ⟨f.heap,(fn,m.action) :: f.methods⟩ (.done ())

theorem field_iff {mode i m f g} :
    Runs machine (field mode i m) f () g ↔
      ∃ fn t u, f.heap.allocate {} = (fn,t) ∧
        Strings.Member.Wrote getter t i m.key (.object fn) mode u ∧
        g = ⟨u,(fn,m.action) :: f.methods⟩ := by
  rw [field,Runs.bind_iff]
  constructor
  · rintro ⟨fn,_,first,next⟩
    obtain ⟨t,alloc,rfl⟩ := heap.frame.mp first
    obtain ⟨_,_,write,bind⟩ := Runs.bind_iff.mp next
    obtain ⟨u,step,rfl⟩ := heap.frame.mp write
    rw [Runs.read_iff,Runs.write_iff] at bind
    cases bind
    exact ⟨fn,t,u,allocate_iff.mp alloc,(Flow.MemberWrite.put_iff fires).mp step,rfl⟩
  rintro ⟨fn,t,u,alloc,write,rfl⟩
  exact ⟨fn,_,heap.frame.mpr ⟨t,allocate_iff.mpr alloc,rfl⟩,
    .bind (heap.frame.mpr ⟨u,(Flow.MemberWrite.put_iff fires).mpr write,rfl⟩) (.read (.write .done))⟩

end JsProof.Test262.StringVisit.VisitFlow
