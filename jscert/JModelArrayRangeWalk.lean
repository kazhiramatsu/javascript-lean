import JModelArrayMethods
import FlowClassSortRun

/-!
The range scheduler executes on its prepared heap. An abrupt walk
commits an exact prefix and the effects of the failing instruction.
Sorting uses the same range walker after reading and ordering the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RangeWalk
open Flow
open Objects.ArrayRange (Ops Action)
variable {S : Type} {ops : Ops S} {h t : Objects.Heap S} {r : Objects.ArrayRange.Request}
  {p : Objects.ArrayRange.Plan} {xs : List Action} {out : Objects.Outcome S Unit}

def Ready (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayRange.Request)
    (p : Objects.ArrayRange.Plan) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion
    (VM.start (RangeSchedule.prepare (ArrayMethods.range ops) r) h)
    (VM.start (.done (.normal p)) t)

theorem ready_iff : Ready ops h r p t ↔ Objects.ArrayRange.prepare ops h r = some (.normal p,t) :=
  Effect.Implements.trace (RangeSchedule.prepare_iff (ArrayMethods.range_ok _) _)

def Run (ops : Ops S) (h : Objects.Heap S) (xs : List Action) (out : Objects.Outcome S Unit) :=
  VM.Trace Linear.expansion
    (VM.start (RangeSchedule.walk (ArrayMethods.range ops) xs) h)
    (VM.start (.done out.1) out.2)

theorem run_iff : Run ops h xs out ↔ Objects.ArrayRange.Steps ops h xs out :=
  VM.execution_iff.trans (RangeSchedule.steps (ArrayMethods.range_ok _))

def Failure (ops : Ops S) (h : Objects.Heap S) (xs : List Action) (out : Objects.Outcome S Unit) :=
  ∃ pre act rest live, xs = pre ++ act :: rest ∧ Run ops h pre (.normal (),live) ∧
    VM.Trace Linear.expansion (VM.start (RangeSchedule.action (ArrayMethods.range ops) act) live)
      (VM.start (.done out.1) out.2) ∧
    ∀ suffix, Run ops h (pre ++ act :: suffix) out

theorem failure (ok : Run ops h xs out) (abrupt : out.1 ≠ .normal ()) :
    Failure ops h xs out := by
  have hooks := ArrayMethods.range_ok (sys := Linear.machine) ops
  obtain ⟨pre,a,rest,live,order,before,fail⟩ :=
    RangeSchedule.committed hooks (VM.execution_iff.mp ok) abrupt
  exact ⟨pre,a,rest,live,order,VM.execution_iff.mpr before,VM.execution_iff.mpr fail,
    fun suffix => VM.execution_iff.mpr (RangeSchedule.failure hooks before fail abrupt suffix)⟩

def Applied (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayRange.Request) (work : Nat)
    (out : Objects.Outcome S Objects.Value) :=
  ∃ p u raw, Ready ops h r p u ∧ p.script.length = work ∧ Run ops u p.script raw ∧
    Objects.Outcome.map (fun _ => p.answer) raw = out ∧
    (raw.1 ≠ .normal () → Failure ops u p.script raw)

theorem applied_iff {work result} : Applied ops h r work result ↔
    ∃ p u raw, Objects.ArrayRange.prepare ops h r = some (.normal p,u) ∧
      p.script.length = work ∧ Objects.ArrayRange.Steps ops u p.script raw ∧
      Objects.Outcome.map (fun _ => p.answer) raw = result := by
  constructor
  · rintro ⟨p,u,raw,ready,size,walk,done,_⟩
    exact ⟨p,u,raw,ready_iff.mp ready,size,run_iff.mp walk,done⟩
  · rintro ⟨p,u,raw,ready,size,walk,done⟩
    have ran := run_iff.mpr walk
    exact ⟨p,u,raw,ready_iff.mpr ready,size,ran,done,failure ran⟩

theorem scheduled {work result} (run : Applied ops h r work result) : ∀ limit, work ≤ limit →
    VM.Trace Linear.expansion (VM.start (RangeSchedule.invoke (ArrayMethods.range ops) r limit) h)
      (VM.start (.done result.1) result.2) := by
  obtain ⟨p,u,raw,start,size,steps,rfl⟩ := applied_iff.mp run
  intro limit enough
  exact ArrayMethods.range_iff.mpr ⟨_,.ready start steps,size ▸ enough⟩

variable {sort : Objects.ArraySort.Ops S} {job : Objects.ArraySort.Request} {cap : Nat}
  {answer : Objects.Outcome S Objects.Value}

def Sorting (sort : Objects.ArraySort.Ops S) (h : Objects.Heap S) (job : Objects.ArraySort.Request)
    (cap : Nat) (answer : Objects.Outcome S Objects.Value) :=
  VM.Trace Linear.expansion
    (VM.start (SortSchedule.invoke (ArrayMethods.range sort.range) sort job cap) h)
    (VM.start (.done answer.1) answer.2)

theorem sort_iff : Sorting sort h job cap answer ↔
    ∃ n, Objects.ArraySort.Executes sort h job answer n ∧ n ≤ cap :=
  SortSchedule.trace_iff (ArrayMethods.range_ok _)

theorem sorted {v} (ok : Sorting sort h job cap (.normal v,t)) :
    ∃ p u live values ordered, Objects.ArraySort.prepare sort h job = some (.normal p,u) ∧
      Objects.ArraySort.Visits sort p u 0 [] (.normal values,live) p.length ∧
      Objects.ArraySort.Ordered p.key values ordered ∧ ordered.Perm values ∧
      Run sort.range live (Objects.ArraySort.script p ordered) (.normal (),t) ∧
      (Objects.ArraySort.script p ordered).length = p.length ∧ p.length ≤ cap ∧
      v = .object p.target := by
  obtain ⟨n,exec,room⟩ := sort_iff.mp ok
  obtain ⟨p,u,live,values,ordered,prep,walk,order,perm,write,len,rfl,result⟩ :=
    Objects.ArraySort.normal_result exec
  exact ⟨p,u,live,values,ordered,prep,walk,order,perm,run_iff.mpr write,len,room,result⟩

end JsProof.JSCert.Registered.RangeWalk
