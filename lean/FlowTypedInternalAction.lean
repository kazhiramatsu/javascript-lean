import FlowTypedInternalLength
import FlowTypedJoinSeparator
import FlowTypedRangeLookup
import FlowTypedWindowObserve

/-! Relate the internal join bound to the actual number of normal
visits. Slice uses a fresh buffer, followed by a missing index check. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternalComposition
open TypedInternal
open TypedSpecies (Input original)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features visits_iff)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open GeneratorMeta (key)
variable {p : TypedInternal.Program} {a : Input} {e : Element} {le : Bool}
  {mem : Bytes} {s : Snapshot} {i n : Nat}
open Objects.ArrayJoin (Visits)
open TypedJoinComposition (usingSeparator models_separator execute execute_iff)
open TypedWindowComposition (select Phases phases_iff Clone clone_iff)
open TypedWindow (output rebase post)
open TypedRangeComposition (member Linked member_iff)
open Values (Text)

theorem scan_iff {d : TypedJoin.Separator} {str : Text} :
    Trace (Flow.JoinSchedule.scan (usingSeparator s d) ⟨s.record.id,n,[44]⟩ 0 [] n)
      (TypedJoin.initial d) (.normal str) (TypedJoin.initial d) ↔
    Visits (TypedJoin.ops (TypedJoin.convert d) s) ⟨s.record.id,n,[44]⟩ (TypedJoin.initial d) 0 []
      (.normal str,TypedJoin.initial d) n := by
  rw [Trace,Flow.VM.execution_iff,Flow.JoinSchedule.scan_iff (models_separator s d),
    Objects.ArrayJoin.scan_iff]
  constructor
  · rintro ⟨work,seen,_⟩
    have eq : work = n := Objects.ArrayJoin.normal_count seen
    exact eq ▸ seen
  · intro ran; exact ⟨n,ran,Nat.le_refl n⟩

def Joined (s : Snapshot) :=
  let d := TypedJoin.Separator.primitive .undef
  let h := TypedJoin.initial d
  ∃ str n, str ≠ [] ∧ Trace (execute s d) h (.normal str) h ∧
    Trace (Flow.JoinSchedule.scan (usingSeparator s d) ⟨s.record.id,n,[44]⟩ 0 [] n)
      h (.normal str) h ∧ ∀ v, Trace (counter 0 n) v () v

theorem joined_iff : Joined s ↔ Rendered s := by
  constructor
  · rintro ⟨str,steps,live,run,seen,eq⟩
    exact ⟨str,steps,live,execute_iff.mp run,scan_iff.mp seen,fun v => counter_iff.mp (eq v)⟩
  · rintro ⟨str,steps,live,run,seen,eq⟩
    exact ⟨str,steps,live,execute_iff.mpr run,scan_iff.mpr seen,fun v => counter_iff.mpr (eq v)⟩

def method (act : Action) (e : Element) : Code Unit Unit :=
  match act with
  | .join => member "join" TypedJoin.method e
  | .slice x y => select e (sliced x y)

def Body (a : Input) (e : Element) (le : Bool) (mem : Bytes) : Action → Prop
  | .join =>
    Linked "join" TypedJoin.method (a.sample.request.layout e .passthrough)
      (a.sample.record e .passthrough).capacity ∧
    Joined (a.sample.snapshot e .passthrough le mem)
  | .slice x y =>
    let w := original a e .passthrough
    ∃ cut t, Phases a .absent e .passthrough le mem (sliced x y) cut t ∧
      Clone w (output w cut .slice) cut (rebase mem) (post w cut (rebase mem) .slice) ∧
      Absent ⟨output w cut .slice,le,post w cut (rebase mem) .slice⟩ 2

theorem body_iff {act : Action} :
    (Trace (method act e) () () () ∧ Body a e le mem act) ↔ Done a e le mem act := by
  cases act with
  | join =>
    rw [Body,Done,joined_iff]
    exact ⟨fun ⟨got,link,render⟩ => ⟨member_iff.mp ⟨got,link⟩,render⟩,
      fun ⟨get,render⟩ => ⟨(member_iff.mpr get).1,(member_iff.mpr get).2,render⟩⟩
  | slice x y =>
    constructor
    · rintro ⟨get,cut,t,ran,copied,stop⟩
      exact ⟨cut,t,phases_iff.mp ⟨get,ran⟩,clone_iff.mp copied,absent_iff.mp stop⟩
    · rintro ⟨cut,t,ran,copied,stop⟩
      obtain ⟨get,done⟩ := phases_iff.mpr ran
      exact ⟨get,cut,t,done,clone_iff.mpr copied,absent_iff.mpr stop⟩

end JsProof.Test262.TypedInternalComposition
