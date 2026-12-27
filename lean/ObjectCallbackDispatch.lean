import ObjectCallbackFrames

/-! A callback event in the observable method trace comes from a loop
using the original method request and its designated invocation rules.
The receiver here is the ToObject result used throughout traversal. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback

variable {S : Type} {ops : Ops S} {r : Request} {i n : Nat} {h t : Heap S} {q : Loop S}

theorem ready_loop (ok : ready ops r i n h = some (.normal q,t)) :
    q.ops = ops ∧ q.request = r ∧ q.receiver = i ∧ q.length = n := by
  rw [ready] at ok
  cases callable : ops.callable h r.callback with
  | false => rw [callable] at ok; cases ok
  | true =>
    rw [ite_eq_left callable] at ok
    cases chosen : r.method.allocation n with
    | none => rw [chosen] at ok; cases ok; exact ⟨rfl,rfl,rfl,rfl⟩
    | some len =>
      rw [chosen] at ok
      obtain ⟨⟨out,after⟩,_,eq⟩ := Assign.map_some ok
      cases out <;> cases eq
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem loop_origin (ok : prepare ops h r = some (.normal q,t)) :
    q.ops = ops ∧ q.request = r ∧ ∃ boxed, ArraySearch.toObject ops.base h r.receiver =
      some (.normal q.receiver,boxed) := by
  rw [prepare] at ok
  obtain ⟨⟨out,a⟩,box,first⟩ := Assign.bind_some_iff.mp ok
  cases out with
  | typeError | throwValue => cases first
  | normal i =>
    obtain ⟨⟨out,b⟩,_,second⟩ := Assign.bind_some_iff.mp first
    cases out with
    | typeError | throwValue => cases second
    | normal v =>
      obtain ⟨⟨out,c⟩,_,third⟩ := Assign.bind_some_iff.mp second
      cases out with
      | typeError | throwValue => cases third
      | normal n =>
        obtain ⟨a',b',eq,_⟩ := ready_loop (ops := ops) (r := r) (i := i)
          (h := c) (n := ArraySearch.toLength n) third
        exact ⟨a',b',a,eq.symm ▸ box⟩

theorem Executes.callback {tr : Trail S} {event : Event} {call : Invocation}
    (ok : Executes ops h r tr) (logged : event ∈ tr.events) (called : event.call = some call) :
    ∃ q : Loop S, q.ops = ops ∧ q.request = r ∧
      (∃ boxed, ArraySearch.toObject ops.base h r.receiver = some (.normal q.receiver,boxed)) ∧
      ∃ prior state x result, Arguments q state event.index x call ∧
        ops.invoke prior call = some result := by
  cases ok with
  | typeError | thrown => cases logged
  | ready prep visits =>
    obtain ⟨a,b,c⟩ := loop_origin prep
    obtain ⟨prior,state,x,result,args,ran⟩ := visits.arguments logged called
    rw [a] at ran
    exact ⟨_,a,b,c,prior,state,x,result,args,ran⟩

end JsProof.Objects.ArrayCallback
