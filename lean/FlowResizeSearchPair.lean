import FlowResizeSearchTrial

/-! The second call starts at the first call's actual final heap.
Conversion changes that heap only after the length has been read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSearch
open IteratorResizeCallback (Memory State)
open IteratorResize (Image owner extent)
open IteratorSearch (Case Ready entry start update Searched)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Trail Visits answer)
open Objects.Assign (lengthKey)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {c : Case} {before after b : Block}
  {left right z : Trail State} {t : Memory}

def pair (c : Case) (e : Element) : Code Memory (Trail State × Trail State) :=
  (trial c e false).bind fun x => (trial c e true).bind fun y => .done (x,y)

theorem pair_iff (ready : Ready c) (initial : Image e le c.buffer before)
    (resized : Image e le (c.buffer.after c.change.size) after) :
    Trace (pair c e) start (left,right) t ↔
      Searched c e le false before left ∧ Searched c e le true after right ∧ right.heap = t := by
  have a := fun {z t} => trial_iff (e:=e) (le:=le) (last:=false) (b:=before) (z:=z) (t:=t)
    ready initial
  have b := fun {z t} => trial_iff (e:=e) (le:=le) (last:=true) (b:=after) (z:=z) (t:=t)
    ready resized
  rw [Trace,Flow.VM.execution_iff,pair,Runs.bind_iff]
  constructor
  · rintro ⟨x,h,first,rest⟩
    obtain ⟨y,v,second,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨one,heap⟩ := a.mp (Flow.VM.execution_iff.mpr first)
    have clean : h = start := heap.symm.trans one.heap
    rw [clean] at second
    exact ⟨one,b.mp (Flow.VM.execution_iff.mpr second)⟩
  · rintro ⟨one,two⟩
    exact ⟨left,start,Flow.VM.execution_iff.mp (a.mpr ⟨one,one.heap⟩),
      Runs.bind_iff.mpr ⟨right,t,Flow.VM.execution_iff.mp (b.mpr two),.done⟩⟩

theorem boundaries (ready : Ready c) (initial : Image e le c.buffer before)
    (resized : Image e le (c.buffer.after c.change.size) after)
    (ran : Trace (pair c e) start (left,right) t) :
    left.heap = start ∧ t = update left.heap ∧ right.heap = t := by
  obtain ⟨one,two,heap⟩ := (pair_iff ready initial resized).mp ran
  have clean : left.heap = start := one.heap
  rw [clean]
  exact ⟨rfl,heap.symm.trans two.heap,heap⟩

end JsProof.Test262.ResizeSearch
