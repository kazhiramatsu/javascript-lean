import ObjectKeyedGroupLoop

/-!
Relate the executable transitions to individual observations. In the
collection mode no conversion callback can be invoked. IteratorClose
is the shared pending-throw rule and retains the post-close heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Groups
open Constructor (Reason)
open Assignment.Closing (Closed close_iff invoke returnKey)
variable {mode : Mode} {S : Type} {ops : Methods S} {req : Request}
  {h t : Heap S} {f g : Frame mode} {v k : Value} {it cb : ObjectId}
  {out : End S mode} {n : Nat}

def Processed (ops : Methods S) (h t : Heap S) (it cb : ObjectId) (v k : Value) :
    (m : Mode) → Frame m → Frame m → Prop
  | .collection,f,g => g = f.group it cb v (canonical k) (collection k) ∧ t = h
  | .property,f,g => ∃ result, ops.toPropertyKey k h = some (result,t) ∧
      g = afterKey f it cb v result

def Step (req : Request) (ops : Methods S) (h : Heap S) (f : Frame mode)
    (t : Heap S) (g : Frame mode) : Prop :=
  match f.stage with
  | .start => g = f.move (select h ops req) ∧ t = h
  | .acquire cb => ∃ result, ops.iterator req.items h = some (result,t) ∧
      g = f.move (arrive cb result)
  | .pull it cb =>
    if maxIndex ≤ count f.rows then g = f.move (.close it .overflow .typeError) ∧ t = h
    else ∃ result, ops.next it h = some (result,t) ∧ g = f.move (yieldStep it cb result)
  | .visit it cb v =>
    ∃ result, ops.effects.call cb .undef (args f v) h = (result,t) ∧
      g = f.move (afterCall it cb v result)
  | .convert it cb v k => Processed ops h t it cb v k mode f g
  | .close it origin why => ∃ result, Closed ops.effects h it (pending why) (result,t) ∧
      g = f.move (.stop origin result)
  | .stop .. => False

inductive Runs (req : Request) (ops : Methods S) :
    Heap S → Frame mode → End S mode → Prop
  | done {h : Heap S} {f : Frame mode} : f.stage = .stop phase result →
      Runs req ops h f ⟨phase,result,h,f.rows,f.valid⟩
  | more {out : End S mode} {h : Heap S} {f : Frame mode} {t : Heap S} {g : Frame mode} :
      Step req ops h f t g → Runs req ops t g out → Runs req ops h f out

theorem process_iff :
    process ops h it cb v k mode f = some (g,t) ↔ Processed ops h t it cb v k mode f g := by
  cases mode with
  | collection =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | property =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact ⟨_,did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,did,rfl⟩

theorem tick_iff : tick req ops h f = some (g,t) ↔ Step req ops h f t g := by
  unfold Step tick
  cases stage : f.stage with
  | stop => exact ⟨fun no => (by cases no),False.elim⟩
  | start =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | acquire =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact ⟨_,did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,did,rfl⟩
  | pull =>
    dsimp only
    by_cases full : maxIndex ≤ count f.rows
    · rw [ite_eq_left full,ite_eq_left full]
      constructor
      · intro ok;cases ok;exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩;rfl
    · rw [ite_eq_right full,ite_eq_right full]
      constructor
      · intro ok
        obtain ⟨⟨_,_⟩,did,done⟩ := Assign.bind_some_iff.mp ok
        cases done;exact ⟨_,did,rfl⟩
      · rintro ⟨_,did,rfl⟩
        exact Assign.bind_some_iff.mpr ⟨_,did,rfl⟩
  | visit it cb v =>
    dsimp only
    constructor
    · intro ok
      cases ok
      exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact congrArg (fun r : Outcome S Value => some (f.move (afterCall it cb v r.1),r.2)) did
  | convert => exact process_iff
  | close =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact ⟨_,close_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,close_iff.mpr did,rfl⟩

end Groups

end JsProof.Objects.Keyed
