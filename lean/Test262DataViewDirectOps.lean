import Test262DataViewDirectCommit

/-! Script bindings and direct metadata observations. The constructor
and prototype identities cannot be created by script allocations.
The three inherited accessors consult the actual live view slots. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction TypedArrayBrands
open DataViewRange (State)
open DataViewBytes (World)

def write (h : World) (s : State) (name : String) (value : V) : World :=
  {h with scope := {s with heap := s.heap.declare name value}}

def bind (h : World) (name : String) (declare : Bool) (init : Init) : Option World := do
  guard ((h.scope.heap.lookup name).isNone = declare)
  match init with
  | .empty => return write h h.scope name .undef
  | .base b =>
    let (value,t) ← b.eval h.scope
    return write h t name value
  | .int8 =>
    let id := (h.scope.heap.withBuffer .int8 0).next
    return write h {h.scope with heap := int8 h.scope.heap} name (.object id)
  | .poison key =>
    return {h with scope := ← h.scope.bind name (.poisoned key) declare}
  | .method key ret =>
    let (method,t) ← DataViewBytes.factory h.scope name key ret
    return {h with scope := t, methods := method :: h.methods}

def Check.eval (s : State) : Check → Option V
  | .typeOf => some (string (typeName s.heap (.object constructor)))
  | .extensible => some (.primitive (.flag functionObject.extensible))
  | .intrinsicParent => functionObject.prototype.map Objects.Value.object
  | .parent name => do
    let _ ← s.slot name
    return .object (← viewObject.prototype)
  | .inherited name => do
    let _ ← s.slot name
    let some (.data x ..) := prototypeObject.own ctorKey | none
    return x
  | .slot name key => do
    let receiver ← s.heap.lookup name
    let .ok x := DataViews.get (DataViewTable.slots s.heap) s.observe receiver key | none
    return x

def Expected.eval (s : State) : Expected → Option V
  | .value v => v.eval s
  | .constructor => some (.object DataViewDirect.constructor)
  | .prototype => some (.object DataViewDirect.prototype)
  | .functionProto => some (.object DataViewDirect.functionProto)

def Thrown.accepts (s : State) (e : Fault) (error : Thrown) : Bool :=
  match error with
  | .type => decide (e.error = .typeError)
  | .range => decide (e.error = .rangeError)
  | .test =>
    match e.error with
    | .thrown (.object id) => s.exceptions.any fun item => decide (item = id)
    | _ => false

theorem type_iff (s : State) (e : Fault) :
    Thrown.accepts s e .type = true ↔ e.error = .typeError :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem range_iff (s : State) (e : Fault) :
    Thrown.accepts s e .range = true ↔ e.error = .rangeError :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem test_iff (s : State) (e : Fault) :
    Thrown.accepts s e .test = true ↔
      ∃ i, e.error = .thrown (.object i) ∧ s.exceptions.any (fun n => decide (n = i)) = true := by
  rw [Thrown.accepts]
  constructor
  · intro ok
    cases err : e.error with
    | thrown value =>
      rw [err] at ok
      cases value with
      | object i => exact ⟨i,rfl,ok⟩
      | _ => cases ok
    | _ => rw [err] at ok;cases ok
  · rintro ⟨i,err,mem⟩
    rw [err];exact mem

theorem prototype_identity {s : State} (known : s.slot name = some slot) :
    Check.eval s (.parent name) = some (.object prototype) ∧
    Check.eval s (.inherited name) = some (.object constructor) := by
  rw [Check.eval,Check.eval,known];exact ⟨rfl,rfl⟩

theorem observed_slot {s : State} {v : V} :
    Check.eval s (.slot name key) = some v ↔
    ∃ receiver, s.heap.lookup name = some receiver ∧
      DataViews.get (DataViewTable.slots s.heap) s.observe receiver key = .ok v := by
  rw [Check.eval]
  constructor
  · intro done
    obtain ⟨receiver,found,more⟩ := Assign.bind_some_iff.mp done
    refine ⟨receiver,found,?_⟩
    cases seen : DataViews.get (DataViewTable.slots s.heap) s.observe receiver key with
    | error e => rw [seen] at more;cases more
    | ok x => rw [seen] at more;cases more;rfl
  · rintro ⟨receiver,found,read⟩
    exact Assign.bind_some_iff.mpr ⟨receiver,found,by rw [read];rfl⟩

end JsProof.Test262.DataViewDirect
