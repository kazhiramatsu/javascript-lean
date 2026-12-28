import ObjectResourceDrain
import Test262AsyncPromise

/-! An async built-in allocates a distinct promise object on every
invocation. Even a failing brand check returns a rejected promise.
The handle in the object heap and the id in the job machine are in
different address spaces. No job runs on the current call stack. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResourcePromise
open Objects
structure Data where
  jobs : Async.State Nat := {}
  functions : List ObjectId := []
  -- A fresh function returned by a disposal getter captures that getter’s environment.
  origin : ObjectId → Option ObjectId := fun _ => none
  promise : ObjectId → Option Nat := fun _ => none

abbrev World := Resources.State Data

def fresh (proto : ObjectId) (h : World) : ObjectId × World :=
  let (i,t) := h.allocate {prototype := some proto}
  let d := h.extra.store
  let u : Data := {d with
    jobs := d.jobs.alloc
    promise := fun j => if j = i then some d.jobs.fresh else d.promise j}
  (i,{t with extra := {t.extra with store := u}})

def save (h : World) (s : Async.State Nat) : World :=
  {h with extra := {h.extra with store := {h.extra.store with jobs := s}}}

def finish (id : Nat) (r : Async.Outcome) (h : World) : Option World :=
  (h.extra.store.jobs.settle id r).map (save h)

def receipt (i : ObjectId) (h : World) : Option (Async.Promise Nat) := do
  let id ← h.extra.store.promise i
  h.extra.store.jobs.lookup id

def success := Async.Outcome.fulfilled (.scalar .undef)

theorem created (proto : ObjectId) (h : World) :
    let (i,t) := fresh proto h
    let s := h.extra.store.jobs
    h.node i = none ∧ t.node i = some {prototype := some proto} ∧
    t.extra.stacks = h.extra.stacks ∧ t.extra.store.promise i = some s.fresh ∧
    receipt i t = some (.pending []) ∧ t.extra.store.jobs.fresh = s.fresh + 1 ∧
    (∀ j o, h.node j = some o → t.node j = some o ∧
      t.extra.store.promise j = h.extra.store.promise j) := by
  let obj : Object := {prototype := some proto}
  have free := h.allocate_fresh obj
  refine ⟨free,h.node_allocate obj,rfl,ite_eq_left rfl,?_,rfl,?_⟩
  · simp only [receipt,ite_true,Option.bind_eq_bind,Option.bind_some]
    exact h.extra.store.jobs.allocated
  · intro j o node
    have ne : j ≠ (h.allocate obj).1 := by
      intro eq
      rw [eq,free] at node
      cases node
    exact ⟨Heap.allocate_preserves node obj,ite_eq_right ne⟩

theorem settle {h : World} {i id : Nat}
    (ref : h.extra.store.promise i = some id)
    (hit : h.extra.store.jobs.lookup id = some (.pending []))
    (r : Async.Outcome) (supported : r.supported = true) :
    let t := save h (h.extra.store.jobs.notify id [] r)
    finish id r h = some t ∧ receipt i t = some (.settled r) ∧
    t.nodes = h.nodes ∧ t.extra.stacks = h.extra.stacks ∧
    t.extra.store.jobs.queue = h.extra.store.jobs.queue ∧
    (∀ other, id ≠ other → t.extra.store.jobs.lookup other = h.extra.store.jobs.lookup other) := by
  refine ⟨?_,?_,rfl,rfl,?_,fun _ ne => Async.State.notify_preserves _ _ _ _ _ ne⟩
  · rw [finish,Async.State.settle_pending hit r supported]
    rfl
  · simp only [save,receipt,ref,Option.bind_eq_bind,Option.bind_some]
    exact Async.State.put_here ..
  · exact List.append_nil _

def makeError (proto : ObjectId) (h : World) : ObjectId × World :=
  let (i,t) := h.allocate {prototype := some proto}
  (i,{t with extra := {t.extra with errorData := fun j => if j = i then true else h.extra.errorData j}})

/-- Immediate paths only. Pending user disposers must be handled
by the continuation machine. -/
def immediate (promiseProto typeErrorProto : ObjectId) (x : Objects.Value)
    (h : World) : Option (ObjectId × World) := do
  let id := h.extra.store.jobs.fresh
  let (i,t) := fresh promiseProto h
  match Resources.beginDispose .async x t with
  | (.normal [],u) => return (i,← finish id success u)
  | (.typeError,u) =>
    let (e,v) := makeError typeErrorProto u
    return (i,← finish id (.rejected (.object e)) v)
  | _ => none

theorem no_wait {h : World} {i : ObjectId} {phase : Resources.Phase}
    (hit : h.extra.stacks i = some (.async,phase))
    (empty : phase = .pending [] ∨ phase = .disposed)
    (pp tp : ObjectId) :
    ∃ j u, immediate pp tp (.object i) h = some (j,u) ∧ h.node j = none ∧
      u.node j = some {prototype := some pp} ∧ receipt j u = some (.settled success) ∧
      u.extra.stacks i = some (.async,.disposed) ∧
      u.extra.store.jobs.queue = h.extra.store.jobs.queue ∧
      u.extra.store.jobs.unhandled = h.extra.store.jobs.unhandled := by
  let t := (fresh pp h).2
  have visible : t.extra.stacks i = some (.async,phase) := hit
  obtain ⟨free,node,_,id,_,_,_⟩ := created pp h
  rcases empty with rfl|rfl
  · let v := Resources.install i .async .disposed t
    have ans := settle (h := v) id h.extra.store.jobs.allocated success rfl
    refine ⟨_,save v (v.extra.store.jobs.notify h.extra.store.jobs.fresh [] success),?_,free,node,
      ans.2.1,Resources.installed ..,ans.2.2.2.2.1,rfl⟩
    have start := (Resources.started visible).2.1
    have done := ans.1
    dsimp only [v,t] at start done
    simp only [immediate,start,done,Option.bind_eq_bind,Option.bind_some]
    rfl
  · have ans := settle (h := t) id h.extra.store.jobs.allocated success rfl
    refine ⟨_,save t (t.extra.store.jobs.notify h.extra.store.jobs.fresh [] success),?_,free,node,
      ans.2.1,visible,ans.2.2.2.2.1,rfl⟩
    have start := (Resources.closed visible).2.2
    have done := ans.1
    dsimp only [t] at start done
    simp only [immediate,start,done,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem wrong_receiver {h : World} {x : Objects.Value}
    (missing : Resources.read .async x h = none) (pp tp : ObjectId) :
    ∃ j e u, immediate pp tp x h = some (j,u) ∧ j ≠ e ∧
      h.node j = none ∧ u.node j = some {prototype := some pp} ∧
      u.node e = some {prototype := some tp} ∧ u.extra.errorData e = true ∧
      receipt j u = some (.settled (.rejected (.object e))) ∧
      u.extra.stacks = h.extra.stacks ∧ u.extra.store.jobs.queue = h.extra.store.jobs.queue ∧
      u.extra.store.jobs.unhandled = h.extra.store.jobs.fresh :: h.extra.store.jobs.unhandled := by
  let t := (fresh pp h).2
  let v := (makeError tp t).2
  let e := (makeError tp t).1
  let j := (fresh pp h).1
  have bad : Resources.read .async x t = none := missing
  have start : Resources.beginDispose .async x t = (.typeError,t) := by
    cases x <;> simp only [Resources.beginDispose,bad]
  obtain ⟨free,node,_,id,_,_,_⟩ := created pp h
  have err := t.allocate_fresh {prototype := some tp}
  have diff : j ≠ e := by
    intro eq
    have present : t.node j = some {prototype := some pp} := node
    have absent : t.node e = none := err
    rw [eq,absent] at present
    cases present
  let r := Async.Outcome.rejected (.object e)
  have ans := settle (h := v) id h.extra.store.jobs.allocated r rfl
  refine ⟨j,e,save v (v.extra.store.jobs.notify h.extra.store.jobs.fresh [] r),?_,diff,
    free,Heap.allocate_preserves node _,t.node_allocate _,ite_eq_left rfl,ans.2.1,rfl,
    ans.2.2.2.2.1,rfl⟩
  have done := ans.1
  dsimp only [r,v,e,t] at start done
  simp only [immediate,start,done,Option.bind_eq_bind,Option.bind_some]
  rfl

end JsProof.Test262.ResourcePromise
