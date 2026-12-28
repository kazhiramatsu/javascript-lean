import ObjectTypedCallback

/-!
A specialization for constant callbacks over a stable dense typed
array. One induction certifies all lengths, including zero. The proof
counts calls and writes independently and retains the event order.
The caller separately validates the destination cell conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Callback.Count
open Values

open ArrayCallback (Method Progress Event Trail)

structure Job where
  map : Bool
  source : ObjectId
  callback : ObjectId
  sink : ObjectId
  cell : Value
  answer : Value
  length : Nat

structure Counter where
  calls : Nat
  writes : Nat

def Job.method (j : Job) : Method := if j.map then .map else .forEach

def Job.plan (j : Job) : Plan Counter where
  hooks := {
    get := fun _ i => if i < j.length then some j.cell else none
    invoke := fun h _ => some (.normal j.answer,
      {h with extra:={h.extra with calls:=h.extra.calls+1}})
    emit := fun h i _ => if i = h.extra.writes then
      some (.normal (),{h with extra:={h.extra with writes:=h.extra.writes+1}}) else none
  }
  method := j.method
  receiver := j.source
  callback := j.callback
  extra := none
  length := j.length
  sink := j.sink

def Job.state (j : Job) (i : Nat) : Heap Counter :=
  ⟨[],i,if j.map then i else 0⟩

def Job.result (j : Job) : Value := if j.map then .object j.sink else .undef

def Job.event (j : Job) (i : Nat) : Event :=
  ⟨i,.normal (some j.cell),some ⟨.object j.callback,.undef,
    [j.cell,ArrayCallback.indexValue i,.object j.source]⟩⟩

def Job.events (j : Job) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => j.event i :: j.events (i+1) n

def Job.done (j : Job) (i n : Nat) : Trail Counter :=
  ⟨.normal j.result,j.state j.length,j.events i n⟩

theorem index (j : Job) (i : Nat) : j.plan.index i = i := by
  obtain ⟨map,_,_,_,_,_,_⟩ := j
  cases map <;> exact Nat.zero_add _

theorem recorded (j : Job) (i : Nat) :
    j.plan.event {} (j.plan.index i) j.cell = j.event i := by
  rw [index]
  obtain ⟨map,_,_,_,_,_,_⟩ := j
  cases map <;> rfl

theorem step (j : Job) (i : Nat) :
    j.plan.loop.present (j.state i) {} (j.plan.index i) j.cell =
      some (.normal (.more {}),j.state (i+1)) := by
  rw [index]
  obtain ⟨map,_,_,_,_,_,_⟩ := j
  cases map
  · rfl
  · change (if i = i then _ else none).map _ = _
    rw [ite_eq_left rfl]
    rfl

theorem range (j : Job) {i n : Nat} (entire : i+n = j.length) :
    Traversal j.plan (j.state i) {} i (j.done i n) := by
  induction n generalizing i with
  | zero =>
    have endAt : ¬ i < j.plan.length := Nat.not_lt.mpr (Nat.le_of_eq entire.symm)
    have finish : j.plan.loop.finish {} = .normal j.result := by
      obtain ⟨map,_,_,_,_,_,_⟩ := j
      cases map <;> rfl
    have equal : j.done i 0 = ⟨j.plan.loop.finish {},j.state i,[]⟩ := by
      rw [finish,Job.done,← entire]
      rfl
    rw [equal]
    exact .done endAt
  | succ n ih =>
    have next : i+1+n = j.length := (Nat.succ_add _ _).trans entire
    have inside : i < j.length := Nat.lt_of_lt_of_eq (Nat.le_add_right (i+1) n) next
    have get : j.plan.hooks.get (j.state i) (j.plan.index i) = some j.cell := by
      rw [index]
      exact ite_eq_left inside
    have result := Traversal.more (q:=j.plan) (p:=i) inside get (step j i) rfl (ih next)
    rw [recorded] at result
    exact result

theorem all (j : Job) :
    Traversal j.plan (j.state 0) j.plan.loop.begin 0 (j.done 0 j.length) := by
  have start : j.plan.loop.begin = ({} : Progress) := by
    obtain ⟨map,_,_,_,_,_,_⟩ := j
    cases map <;> rfl
  rw [start]
  exact range j (Nat.zero_add _)

theorem length (j : Job) (i n : Nat) : (j.events i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i+1))

theorem position {j : Job} {i n : Nat} {event : Event} (member : event ∈ j.events i n) :
    ∃ k, i ≤ k ∧ k < i+n ∧ event = j.event k := by
  induction n generalizing i with
  | zero => cases member
  | succ n ih =>
    rcases List.mem_cons.mp member with hit | later
    · exact ⟨i,Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos _),hit⟩
    obtain ⟨k,low,high,eq⟩ := ih later
    rw [Nat.succ_add] at high
    exact ⟨k,Nat.le_trans (Nat.le_add_right _ _) low,high,eq⟩

end JsProof.Objects.TypedArrays.Callback.Count
