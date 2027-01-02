import JModelArrayLengthEffects
import Test262ArraySize

/-!
Each local definition gets its own attribute object and, if requested,
a preliminary lock. The trace records the result heaps in reverse order.
In the cross-realm case the new RangeError belongs to the executing
realm even when the receiver belongs to the other one.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.LengthCalls
open Test262 Test262.ArraySize
open ArrayLengthVM
open GeneratorMeta (key)
open Objects.Assign (lengthKey)
open Objects.Arrays (lengthDesc)
variable {a : ArraySize.Attempt} {xs : List ArraySize.Attempt} {log final : List Memory} {t : Memory}

def Trial (a : ArraySize.Attempt) (t : Memory) :=
  (a.locked = true →
    Run (invoke (methods 3) 2 (.define .object (.object 7))) lockStart
      (.normal (.object 2),sealedLength) ∧
    (initial a.locked).node 2 = some (freshArray.put lengthKey (lengthDesc 0 false))) ∧
  (initial a.locked).node a.prepare.1 = none ∧
  a.prepare.2.node a.prepare.1 = some a.fields.desc ∧
  (∃ raw, Run (applyFields (methods 3) 2 a.fields.fields) a.prepare.2 raw ∧
    a.request.report 2 raw = (a.expect.status a.prepare.2,t)) ∧
  (a.expect = .rangeError →
    let e := a.prepare.2.nodes.length
    a.prepare.2.node e = none ∧ Read inert t e (key "constructor") (.object e) 2
      (.normal (.object 4),t))

theorem trial_iff :
    Trial a t ↔ Run (invoke (methods 3) 2 a.request) a.prepare.2 (a.expect.status a.prepare.2,t) ∧
      (a.expect = .rangeError →
        let e := a.prepare.2.nodes.length
        a.prepare.2.node e = none ∧ Objects.Get inert t e (key "constructor") (.object e) 2
          (.normal (.object 4),t)) := by
  rw [invoked_iff]
  constructor
  · rintro ⟨_,_,_,⟨raw,ran,done⟩,seen⟩
    exact ⟨⟨raw,definition.mpr (applied_iff.mp ran),done⟩,fun bad =>
      ⟨(seen bad).1,read_iff.mp (seen bad).2⟩⟩
  · rintro ⟨⟨raw,ran,done⟩,seen⟩
    refine ⟨?_,(initial a.locked).allocate_fresh a.fields.desc,
      (initial a.locked).node_allocate a.fields.desc,
      ⟨raw,applied_iff.mpr (definition.mp ran),done⟩,
      fun bad => ⟨(seen bad).1,read_iff.mpr (seen bad).2⟩⟩
    intro locked
    rw [locked]
    exact ⟨invoked_iff.mpr applied_lock.1,applied_lock.2⟩

theorem trial_unique {other} (left : Trial a t) (right : Trial a other) : t = other :=
  congrArg Prod.snd (unique (trial_iff.mp left).1 (trial_iff.mp right).1)

def Record (log : List Memory) (a : ArraySize.Attempt) (final : List Memory) :=
  ∃ h, Trial a h ∧ final = h :: log

theorem record_iff : (∃ final, Series.Path Record log xs final) ↔
    ∀ a ∈ xs, a.Passed := by
  induction xs generalizing log with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => ⟨log,Series.empty.mpr rfl⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨final,path⟩ a mem
      obtain ⟨mid,⟨h,one,_⟩,tail⟩ := Series.cons.mp path
      cases mem with
      | head =>
        obtain ⟨ran,check⟩ := trial_iff.mp one
        exact ⟨h,invoked_iff.mp ran,check⟩
      | tail _ m => exact (ih (log:=mid)).mp ⟨final,tail⟩ a m
    · intro all
      obtain ⟨h,ran,check⟩ := all x (.head _)
      obtain ⟨last,tail⟩ := (ih (log:=h::log)).mpr (fun a m => all a (.tail x m))
      exact ⟨last,Series.cons.mpr ⟨_,⟨h,trial_iff.mpr ⟨invoked_iff.mpr ran,check⟩,rfl⟩,tail⟩⟩

theorem exact_log (path : Series.Path Record log xs final) :
    final.length = log.length + xs.length ∧
      ∀ other, Series.Path Record log xs other → other = final := by
  induction xs generalizing log with
  | nil =>
    rw [← Series.empty.mp path]
    exact ⟨rfl,fun _ alt => (Series.empty.mp alt).symm⟩
  | cons x xs ih =>
    obtain ⟨_,⟨h,one,rfl⟩,tail⟩ := Series.cons.mp path
    obtain ⟨length,any⟩ := ih tail
    refine ⟨?_,?_⟩
    · rw [length,List.length_cons,List.length_cons,Nat.add_right_comm,Nat.add_assoc]
    · intro other alt
      obtain ⟨_,⟨u,also,rfl⟩,rest⟩ := Series.cons.mp alt
      cases trial_unique one also
      exact any other rest

open Foreign (arrayId here otherRange localRange allocated faultId)
def ForeignRun (n : Values.Number) :=
  Foreign.overflow n ∧
  (∀ strict, Run (invoke (methods here) arrayId (.assign strict (.primitive (.number n)))) Foreign.start
    (.throwValue (.object faultId),allocated.2)) ∧
  Foreign.start.node faultId = none ∧ allocated.2.node arrayId = some Foreign.receiver ∧
  allocated.2.node faultId = some {prototype:=some here} ∧
  ∀ call, Read call allocated.2 faultId (key "constructor") (.object faultId) 2
      (.normal (.object localRange),allocated.2) ∧
    ¬ Read call allocated.2 faultId (key "constructor") (.object faultId) 2
      (.normal (.object otherRange),allocated.2)

inductive Seen : Bool → ArraySize.Program → Prop where
  | localCalls {xs result} : xs ≠ [] → Series.Path Record [] xs result → Seen false (.localCalls xs)
  | cross {n} : ForeignRun n → Seen true (.otherRealm n .rangeError)

theorem seen_iff {host : Bool} {p : ArraySize.Program} : Seen host p ↔ Passed host p := by
  constructor
  · intro ok
    cases ok with
    | localCalls some path => exact .localDone some (record_iff.mp ⟨_,path⟩)
    | cross run =>
      exact .elsewhere run.1 (fun b => invoked_iff.mp (run.2.1 b))
        (fun call => read_iff.mp (run.2.2.2.2.2 call).1)
  · intro ok
    cases ok with
    | localDone some ran =>
      obtain ⟨_,path⟩ := (record_iff (log:=[])).mpr ran
      exact .localCalls some path
    | elsewhere over ran check =>
      obtain ⟨_,fresh,receiver,proto,_⟩ := Foreign.current_error inert
      refine .cross ⟨over,fun b => invoked_iff.mpr (ran b),fresh,receiver,proto,?_⟩
      exact fun call => ⟨read_iff.mpr (check call),
        fun alt => (Foreign.current_error call).2.2.2.2.2 (read_iff.mp alt)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {world : W}
    {host mode : Bool} {src : String} :
    Pass host mode src ↔ Accepted sys world lexAll parse mode src (Seen host) :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.LengthCalls
