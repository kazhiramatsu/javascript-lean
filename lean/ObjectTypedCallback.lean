import ObjectCallbackFrames
import ObjectArrayIndex
import ObjectTypedArray

/-!
ECMA-262 (2025) §§23.2.3.8, 10–15, 22–24 and 29. Share the
ordinary callback dispatch, index direction, accumulator and short-circuit
rules. A typed loop starts after validation with the internal length and
always performs Get, never HasProperty. Its sink is the map target or
the private kept list. Filter allocation follows successful traversal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Callback
open Values

open ArrayCallback (Method Request Invocation Progress Loop Control Trail)

structure Hooks (S : Type) where
  get : Heap S → Nat → Option Value
  invoke : Heap S → Invocation → Option (Outcome S Value)
  emit : Heap S → Nat → Value → Option (Outcome S Unit)

structure Plan (S : Type) where
  hooks : Hooks S
  method : Method
  receiver : ObjectId
  callback : ObjectId
  extra : Option Value
  length : Nat
  sink : ObjectId

variable {S : Type}

def Hooks.ops (c : Hooks S) : ArrayCallback.Ops S where
  base := {
    box := fun _ _ => none
    convert := fun _ _ => none
    has := fun h _ _ => some (.normal true,h)
    get := fun h _ k => do
      let x ← c.get h (← k.arrayIndex)
      return (.normal x,h)
  }
  callable := fun _ _ => true
  invoke := c.invoke
  allocate := fun _ _ _ => none
  create := fun h _ i x => c.emit h i x

def Plan.loop (q : Plan S) : Loop S :=
  let dest := match q.method with
    | .map | .filter => some q.sink
    | _ => none
  ⟨q.hooks.ops,⟨q.method,.object q.receiver,.object q.callback,q.extra⟩,q.receiver,q.length,dest⟩

def Plan.index (q : Plan S) (pos : Nat) := q.loop.window.index pos

def Plan.event (q : Plan S) (s : Progress) (i : Nat) (x : Value) : ArrayCallback.Event :=
  ⟨i,.normal (some x),q.loop.callFor s i x⟩

def Plan.run (q : Plan S) (h : Heap S) :=
  q.loop.scan h q.loop.begin 0 q.length

section
variable {q : Plan S} {h t : Heap S} {p i : Nat} {s : Progress} {out : Trail S}

theorem in_bounds (ok : p < q.length) : q.index p < q.length :=
  ArraySearch.Window.within (w:=q.loop.window) ok

theorem direct (ok : i < Arrays.maxLength) :
    q.loop.probe h i = (q.hooks.get h i).map (fun v => (.normal (some v),h)) := by
  have exact : ArraySearch.read q.loop.ops.base h q.receiver (Assign.indexKey i) =
      (q.hooks.get h i).map (fun v => (.normal (some v),h)) := by
    unfold ArraySearch.read
    change ((Assign.indexKey i).arrayIndex.bind fun j =>
      (q.hooks.get h j).bind fun x => some (Completion.normal x,h)).map _ = _
    rw [Arrays.indexKey_parses ok]
    dsimp only [Option.bind]
    cases q.hooks.get h i <;> rfl
  rw [ArrayCallback.Loop.probe]
  cases q.loop.method.probe <;> exact exact

end

-- The relation below is stated directly with the typed receiver Get.
-- A reduction seed has no invocation. Failure retains all earlier effects.
inductive Traversal (q : Plan S) : Heap S → Progress → Nat → Trail S → Prop where
  | done : ¬ p < q.length → Traversal q h s p ⟨q.loop.finish s,h,[]⟩
  | stop : p < q.length → q.hooks.get h (q.index p) = some x →
      q.loop.present h s (q.index p) x = some (result,t) →
      ArrayCallback.nextStep result = .finish answer →
      Traversal q h s p ⟨answer,t,[q.event s (q.index p) x]⟩
  | more : p < q.length → q.hooks.get h (q.index p) = some x →
      q.loop.present h s (q.index p) x = some (result,t) →
      ArrayCallback.nextStep result = .advance u → Traversal q t u (p+1) tail →
      Traversal q h s p (tail.prepend (q.event s (q.index p) x))

variable {q : Plan S} {h t : Heap S} {p i : Nat} {s : Progress} {out : Trail S}

theorem position (bound : q.length ≤ Arrays.maxLength) (ok : p < q.length)
    (hit : q.loop.tick h s p = some step) :
    ∃ x, q.hooks.get h (q.index p) = some x ∧
      q.loop.present h s (q.index p) x = some (step.result,step.heap) ∧
      step.event = q.event s (q.index p) x := by
  obtain ⟨slot,read,apply,logged⟩ := ArrayCallback.tick_iff.mp hit
  change q.loop.probe h (q.index p) = some slot at read
  rw [direct (q:=q) (Nat.lt_of_lt_of_le (in_bounds ok) bound)] at read
  obtain ⟨x,get,rfl⟩ := Assign.map_some read
  exact ⟨x,get,apply,logged⟩

theorem traversed (bound : q.length ≤ Arrays.maxLength)
    (run : ArrayCallback.Visits q.loop h s p out) :
    Traversal q h s p out := by
  induction run with
  | done ok => exact .done ok
  | stop ok done endAt =>
    obtain ⟨x,get,applied,record⟩ := position bound ok done
    rw [record]
    exact .stop ok get applied endAt
  | more ok done advance _ ih =>
    obtain ⟨x,get,applied,record⟩ := position bound ok done
    rw [record]
    exact .more ok get applied advance ih

theorem checked (bound : q.length ≤ Arrays.maxLength) (run : q.run h = some out) :
    Traversal q h q.loop.begin 0 out ∧ out.events.length ≤ q.length := by
  obtain ⟨done,limit⟩ := ArrayCallback.scan_iff.mp run
  exact ⟨traversed bound done,limit⟩

theorem visited {event : ArrayCallback.Event} (trace : Traversal q h s p out) (whereAt : event ∈ out.events) :
    ∃ state pos progress x, pos < q.length ∧ q.hooks.get state (q.index pos) = some x ∧
      event = q.event progress (q.index pos) x := by
  induction trace with
  | done => cases whereAt
  | stop hit get _ _ => exact ⟨_,_,_,_,hit,get,List.mem_singleton.mp whereAt⟩
  | more hit get _ _ _ ih =>
    rcases List.mem_cons.mp whereAt with first | rest
    · exact ⟨_,_,_,_,hit,get,first⟩
    · exact ih rest

end JsProof.Objects.TypedArrays.Callback
