import JModelArraySequenceCounter
import FlowClassOrdinaryGet

/-!
The ordinary helper's provisional instance and the actual empty
array are allocated on successive heaps. Both Array() and new Array()
use the intrinsic constructor with its own prototype in these scripts.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Objects Arrays Flow.Counter
open Test262.ArraySequence
open Test262
open Test262.ArrayOf (initial globalId)
open Test262.IteratorBuild.Id (arrayProto arrayCtor)
open Test262.GeneratorMeta (key)
variable {h t : Memory} {id : ObjectId} {o : Object} {args : List Objects.Value} {ctor : Bool}

def send {S : Type} (call : Calls S) : Flow.OrdinaryAccess.Dispatcher S Empty Unit :=
  fun i self args => .action (fun s => some (call i self args s)) "getter"

theorem dispatch {S : Type} (call : Calls S) :
    Flow.OrdinaryAccess.Dispatches system (send call) call := by
  intro i self args s r u
  exact Flow.Runs.action_iff

def Seen (h : Memory) (base : ObjectId) (k : Key) (target : ObjectId) :=
  ∀ call, Trace (Flow.OrdinaryAccess.get (send call) base k (.object base) 1)
    h (.normal (.object target)) h

theorem seen_iff {i j : ObjectId} {k : Key} :
    Seen h i k j ↔ ∀ call, Get call h i k (.object i) 1 (.normal (.object j),h) := by
  apply forall_congr'
  intro call
  rw [trace_iff,Flow.OrdinaryAccess.get_iff (dispatch call) _ _ _ _,← Objects.get_iff]

def Bound (h : Memory) :=
  Seen h globalId (key "Array") arrayCtor ∧
  ArrayOf.isConstructor h (.object arrayCtor) = true ∧ Seen h arrayCtor protoKey arrayProto

theorem bound_iff : Bound h ↔ arrayBinding h :=
  and_congr seen_iff (and_congr Iff.rfl seen_iff)

def allocate (o : Object) : Code Memory ObjectId :=
  .read fun s => .write (s.allocate o).2 (.done (s.allocate o).1)

theorem allocated : Trace (allocate o) h id t ↔ Created h o id t := by
  rw [trace_iff,allocate,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact created h o
  · intro ok
    exact ⟨congrArg Prod.fst ok.1,congrArg Prod.snd ok.1⟩

def constructor (args : List Objects.Value) : Code Memory (Object × ObjectId) :=
  match construct (some arrayProto) args with
  | none => .blocked "invalid array length"
  | some x => (allocate x).bind fun i => .done (x,i)

theorem construct_trace : Trace (constructor args) h (o,id) t ↔
    Constructs (some arrayProto) args (some o) ∧ Created h o id t := by
  rw [← construct_iff,constructor]
  cases construct (some arrayProto) args with
  | none =>
    rw [trace_iff]
    exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | some built =>
    rw [bind_iff]
    constructor
    · rintro ⟨i,u,alloc,done⟩
      obtain ⟨same,rfl⟩ := Flow.Runs.done_iff.mp (trace_iff.mp done)
      cases same
      exact ⟨rfl,allocated.mp alloc⟩
    · rintro ⟨eq,create⟩
      cases eq
      exact ⟨_,_,allocated.mpr create,trace_iff.mpr .done⟩

inductive Call (h : Memory) (args : List Objects.Value) : Bool → Object → ObjectId → Memory → Prop
  | direct {o : Object} {id : ObjectId} {t : Memory} : Bound h → Trace (constructor args) h (o,id) t → Call h args true o id t
  | implicit {o : Object} {id : ObjectId} {t : Memory} : Call h args true o id t → Call h args false o id t

theorem call_iff : Call h args ctor o id t ↔ Called h args ctor o id t := by
  constructor
  · intro ran
    induction ran with
    | implicit _ ih => exact .invoke ih
    | direct seen built =>
      obtain ⟨items,alloc⟩ := construct_trace.mp built
      exact .construct (bound_iff.mp seen) items alloc
  · intro ran
    induction ran with
    | invoke _ ih => exact .implicit ih
    | construct seen items alloc =>
      exact .direct (bound_iff.mpr seen) (construct_trace.mpr ⟨items,alloc⟩)

theorem installed (ran : Call h args ctor o id t) :
    h.node id = none ∧ t.node id = some o ∧ ∀ j x, h.node j = some x → t.node j = some x := by
  induction ran with
  | direct _ built => exact (construct_trace.mp built).2.2
  | implicit _ ih => exact ih

def Probed (want : Bool) :=
  Bound initial ∧ ArrayOf.isConstructor initial (.object IteratorBuild.Id.ctor) = true ∧
  (∃ empty, literal (some arrayProto) [] = some empty ∧ lengthOf empty = some (0,true)) ∧
  ∃ i t j u, Trace (allocate provisional) initial i t ∧ want = true ∧
    Call t [] true (build (some arrayProto) 0 []) j u

theorem probed_iff {wanted : Bool} : Probed wanted ↔ Probe wanted := by
  refine and_congr bound_iff (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · rintro ⟨i,t,j,u,first,ok,second⟩
    have fresh := allocated.mp first
    have live := installed second
    refine ⟨i,t,j,u,fresh,ok,call_iff.mp second,?_,live.2.2 i _ fresh.2.2.1⟩
    rintro rfl
    cases live.1.symm.trans fresh.2.2.1
  · rintro ⟨i,t,j,u,first,ok,second,_⟩
    exact ⟨i,t,j,u,allocated.mpr first,ok,call_iff.mpr second⟩

end JsProof.JSCert.Registered.ArraySequenceVM
