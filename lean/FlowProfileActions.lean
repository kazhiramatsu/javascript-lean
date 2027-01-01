import FlowProfile

/-! Each action of the common algorithm agrees with the profile, up to
and including the completion and heap of a callback or property write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile
open Observation (exit record)
open Objects (Completion Outcome)
open Objects.ArrayCallback (Ops Progress Control Event Trail Tick nextStep)

variable {S : Type} {ops : Ops S} {q : Objects.ArrayCallback.Loop S}
  {r : Input} {h : Store S} {p : Progress} {pos : Nat}

theorem ready (ops : Ops S) (h : Store S) (r : Input) (i n : Nat) :
    Flat ops h (Algorithm.ready (hooks ops) r i n) (Objects.ArrayCallback.ready ops r i n h) view := by
  intro log
  rw [Algorithm.ready]
  apply Corresponds.read
  change Corresponds _ _ (Algorithm.select (hooks ops).allocate (ops.callable h r.callback) r i n) _ _
  rw [Algorithm.select,Objects.ArrayCallback.ready]
  split
  · cases r.method.allocation n with
    | none => exact .pure rfl
    | some len =>
      exact ((Flat.operation (ops := ops) (h := h) (fun u => ops.allocate u i len)).map
        (k := fun a => ⟨r,i,n,some a⟩)
        (ref := fun a => ⟨ops,r,i,n,some a⟩) (g := view) (fun _ => rfl)) log
  · exact .pure rfl

theorem prepare (ops : Ops S) (h : Store S) (r : Input) :
    Flat ops h (Algorithm.prepare (hooks ops) r) (Objects.ArrayCallback.prepare ops h r) view := by
  rw [Algorithm.prepare,Objects.ArrayCallback.prepare]
  refine (Flat.operation (fun u => Objects.ArraySearch.toObject ops.base u r.receiver)).bind fun i t => ?_
  refine (Flat.operation (fun u => ops.base.get u i Objects.Assign.lengthKey)).bind fun size u => ?_
  refine (Flat.operation (fun w => ops.base.convert w size)).bind fun value v => ?_
  exact ready ops v r i (Objects.ArraySearch.toLength value)

theorem read (ops : Ops S) (h : Store S) (i : Nat) (k : Key) :
    Flat ops h (Algorithm.read (hooks ops) i k) (Objects.ArraySearch.read ops.base h i k) id :=
  (Flat.operation (fun u => ops.base.get u i k)).map fun _ => rfl

theorem probe (q : Objects.ArrayCallback.Loop S) (h : Store S) (k : Nat) :
    Flat q.ops h (Algorithm.probe (hooks q.ops) (view q) k) (q.probe h k) id := by
  unfold Algorithm.probe Objects.ArrayCallback.Loop.probe Objects.ArraySearch.probe
  rw [show (view q).method = q.method from rfl]
  cases q.method.probe with
  | includes => exact read _ _ _ _
  | indexOf | lastIndexOf =>
    refine (Flat.operation (fun u => q.ops.base.has u q.receiver (Objects.Assign.indexKey k))).bind
      fun hit u => ?_
    cases hit with
    | true => exact read _ _ _ _
    | false => exact .pure rfl

theorem store (q : Objects.ArrayCallback.Loop S) (h : Store S) (k : Nat) (x : Val) (p : Progress) :
    Flat q.ops h (Algorithm.store (hooks q.ops).create (view q) k x p) (q.store h k x p) id := by
  rw [Algorithm.store,Objects.ArrayCallback.Loop.store,show (view q).target = q.target from rfl]
  cases q.target with
  | none => exact fun _ => .blocked _
  | some i => exact (Flat.operation (fun u => q.ops.create u i k x)).map fun _ => rfl

theorem result (q : Objects.ArrayCallback.Loop S) (h : Store S)
    (p : Progress) (k : Nat) (x answer : Val) :
    Flat q.ops h (Algorithm.result (hooks q.ops).create (view q) p k x answer)
      (q.result h p k x answer) id := by
  rw [Algorithm.result,Objects.ArrayCallback.Loop.result,
    show (view q).method = q.method from rfl,truth_same]
  cases q.method with
  | map => exact store q h k answer p
  | filter =>
    cases truth answer with
    | true => exact store _ _ _ _ _
    | false => exact .pure rfl
  | _ => exact .pure rfl

theorem present (q : Objects.ArrayCallback.Loop S) (h : Store S)
    (p : Progress) (k : Nat) (x : Val) :
    Flat q.ops h (Algorithm.present (hooks q.ops).create (hooks q.ops).invoke (view q) p k x)
      (q.present h p k x) id := by
  rw [Algorithm.present,Objects.ArrayCallback.Loop.present,
    show (view q).callFor p k x = q.callFor p k x from rfl]
  cases q.callFor p k x with
  | none => exact .pure rfl
  | some call => exact (Flat.invoke call).bind fun answer u => result _ _ _ _ _ answer

theorem consume (q : Objects.ArrayCallback.Loop S) (h : Store S)
    (p : Progress) (k : Nat) (obs : Objects.Completion (Option Val)) :
    Flat q.ops h (Algorithm.consume (hooks q.ops) (view q) p k (exit id obs))
      (q.applySlot p k (obs,h)) id := by
  cases obs with
  | normal value =>
    cases value with
    | none => exact .pure rfl
    | some x => exact present _ _ _ _ _
  | typeError => exact .typeError
  | throwValue => exact fun _ => .pure rfl

end JsProof.Flow.Callback.Profile
