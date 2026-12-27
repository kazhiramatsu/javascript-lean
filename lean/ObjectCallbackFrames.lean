import ObjectArrayCallbackTrace
import ObjectAssignBox
import ObjectArrayCreate

/-! ECMA-262 (2025), OrdinaryCallBindThis and array callback dispatch.
A normal non-arrow function receives its supplied this value in strict
code. Non-strict calls replace a nullish value with the realm's global
this binding and allocate fresh primitive wrappers. These semantics do
not bind the formals. All arguments remain available independently. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback
open Values

variable {S : Type}

def boxable : Value → Bool
  | .object _ | .primitive .undef | .primitive .null => false
  | _ => true

def bindThis (box : Assign.Boxing S) (global : ObjectId) (strict : Bool) (h : Heap S)
    (v : Value) : Option (Value × Heap S) := do
  if strict then return (v,h)
  match v with
  | .object i => return (.object i,h)
  | .primitive .undef | .primitive .null => return (.object global,h)
  | _ =>
    let (.normal i,t) ← box h v | none
    return (.object i,t)

inductive BindsThis (box : Assign.Boxing S) (global : ObjectId) (h : Heap S) :
    Bool → Value → Value → Heap S → Prop
  | exactValue : BindsThis box global h true x x h
  | reference : BindsThis box global h false (.object i) (.object i) h
  | null : BindsThis box global h false (.primitive .null) (.object global) h
  | undef : BindsThis box global h false .undef (.object global) h
  | wrapper : boxable v = true → box h v = some (.normal i,t) →
      BindsThis box global h false v (.object i) t

variable {box : Assign.Boxing S} {global i : ObjectId} {mode : Bool}
  {h t : Heap S} {x y : Value}

theorem strict_this : bindThis box global true h x = some (x,h) := rfl

theorem object_this : bindThis box global mode h (.object i) = some (.object i,h) := by
  cases mode <;> rfl

theorem wrapped_this (eligible : boxable x = true) :
    bindThis box global false h x = some (y,t) ↔
      ∃ j, box h x = some (.normal j,t) ∧ y = .object j := by
  have eq : bindThis box global false h x = (do
      let (.normal j,next) ← box h x | none
      return (.object j,next)) := by
    cases x with
    | object => cases eligible
    | symbol => rfl
    | primitive d => cases d <;> first | rfl | cases eligible
  rw [eq]
  constructor
  · intro ok
    obtain ⟨⟨result,after⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal j => cases rest; exact ⟨j,called,rfl⟩
    | _ => cases rest
  · rintro ⟨j,called,rfl⟩
    rw [called]
    rfl

theorem bindThis_iff : bindThis box global mode h x = some (y,t) ↔
    BindsThis box global h mode x y t := by
  constructor
  · intro ok
    cases mode with
    | true => cases ok; exact .exactValue
    | false =>
      cases ready : boxable x with
      | true =>
        obtain ⟨j,called,rfl⟩ := (wrapped_this ready).mp ok
        exact .wrapper ready called
      | false =>
        cases x with
        | object => cases ok; exact .reference
        | symbol => cases ready
        | primitive d =>
          cases d with
          | undef => cases ok; exact .undef
          | null => cases ok; exact .null
          | _ => cases ready
  · intro bound
    cases bound with
    | exactValue | reference | null | undef => rfl
    | wrapper ready called => exact (wrapped_this ready).mpr ⟨_,called,rfl⟩

theorem BindsThis.unique {z : Value} {u : Heap S}
    (a : BindsThis box global h mode x y t) (b : BindsThis box global h mode x z u) :
    (y,t) = (z,u) := Option.some.inj ((bindThis_iff.mpr a).symm.trans (bindThis_iff.mpr b))

theorem wrapper_fresh {proto : Value → Option ObjectId} {record : S → ObjectId → Value → S}
    (eligible : boxable x = true)
    (bound : BindsThis (Assign.freshBox proto record) global h false x y t) :
    ∃ j o, y = .object j ∧ Assign.wrapper proto x = some o ∧ h.node j = none ∧
      t.node j = some o ∧ t.extra = record h.extra j x := by
  obtain ⟨j,ok,rfl⟩ := (wrapped_this eligible).mp (bindThis_iff.mpr bound)
  obtain ⟨i,o,wrap,actual,fresh,stored,recorded,_⟩ := Assign.freshBox_effect ok
  have same : j = i := Completion.normal.inj actual
  subst i
  exact ⟨j,o,rfl,wrap,fresh,stored,recorded⟩

inductive Arguments (q : Loop S) (s : Progress) (k : Nat) (element : Value) :
    Invocation → Prop
  | ordinary : q.method.folds = false →
      Arguments q s k element ⟨q.request.callback,q.request.extra.getD .undef,
        [element,indexValue k,.object q.receiver]⟩
  | fold : q.method.folds = true → s.accumulator = some acc →
      Arguments q s k element ⟨q.request.callback,.undef,
        [acc,element,indexValue k,.object q.receiver]⟩

variable {q : Loop S} {s : Progress} {k : Nat} {call : Invocation}

theorem arguments_iff : q.callFor s k x = some call ↔ Arguments q s k x call := by
  constructor
  · intro chosen
    cases sort : q.method.folds with
    | false => rw [ordinary_call sort] at chosen; cases chosen; exact .ordinary sort
    | true =>
      cases current : s.accumulator with
      | none => rw [Loop.callFor,sort,current] at chosen; cases chosen
      | some v => rw [fold_call sort current] at chosen; cases chosen; exact .fold sort current
  · intro args
    cases args with
    | ordinary regular => exact ordinary_call regular
    | fold reducer current => exact fold_call reducer current

theorem Arguments.count (args : Arguments q s k x call) :
    call.args.length = if q.method.folds then 4 else 3 := by
  cases args with
  | ordinary method => rw [method]; rfl
  | fold method _ => rw [method]; rfl

theorem Arguments.receiver (args : Arguments q s k x call) :
    call.args.getLast? = some (.object q.receiver) := by cases args <;> rfl

theorem Arguments.original_index (args : Arguments q s k x call) :
    (call.args.drop (if q.method.folds then 2 else 1)).head? = some (indexValue k) := by
  cases args with
  | ordinary method => rw [method]; rfl
  | fold method _ => rw [method]; rfl

theorem Visits.arguments {event : Event} {p : Nat} {out : Trail S}
    (steps : Visits q h s p out) (logged : event ∈ out.events)
    (called : event.call = some call) :
    ∃ prior state x result, Arguments q state event.index x call ∧
      q.ops.invoke prior call = some result := by
  obtain ⟨_,state,_,tick,_,_,ran,rfl⟩ := steps.locate logged
  obtain ⟨x,prior,result,_,chosen,invoked,_⟩ := actual_invocation ran called
  exact ⟨prior,state,x,result,arguments_iff.mp chosen,invoked⟩

/-- The observable data of an arguments object. This projection is exact
for these keys until a mapped formal or its corresponding property is
changed. Code reading callee, @@iterator and descriptors is excluded. -/
def argumentRecord (proto : ObjectId) (vs : List Value) : Object :=
  {prototype := some proto, properties :=
    (Assign.lengthKey,.data (indexValue vs.length) true false true) :: Arrays.cells 0 (vs.map some)}

theorem argument_length (proto : ObjectId) (vs : List Value) :
    (argumentRecord proto vs).own Assign.lengthKey =
      some (.data (indexValue vs.length) true false true) := rfl

theorem argument_cells (vs : List Value) (i : Nat) :
    Arrays.slot (vs.map some) i = (vs.drop i).head? := by
  induction vs generalizing i with
  | nil => cases i <;> rfl
  | cons v vs ih => cases i with
    | zero => rfl
    | succ n => exact ih n

theorem argument_index (proto : ObjectId) {vs : List Value} (small : vs.length ≤ Arrays.maxLength)
    {i : Nat} (bounded : i < Arrays.maxLength) :
    (argumentRecord proto vs).own (Assign.indexKey i) = (vs.drop i).head?.map Descriptor.fresh := by
  have hit := Arrays.build_slot (some proto) vs.length (xs := vs.map some)
    (by rw [List.length_map]; exact small) bounded
  rw [argument_cells] at hit
  have ne := Arrays.indexKey_not_length bounded
  let rest : Object := {properties := Arrays.cells 0 (vs.map some)}
  change (if Assign.indexKey i = Assign.lengthKey then some (.data (indexValue vs.length)
    true false true) else rest.own (Assign.indexKey i)) = _
  change (if Assign.indexKey i = Assign.lengthKey then some (Arrays.lengthDesc vs.length true)
    else rest.own (Assign.indexKey i)) = _ at hit
  rw [ite_eq_right ne] at hit ⊢
  exact hit

theorem Arguments.observed (args : Arguments q s k x call) (proto : ObjectId)
    {i : Nat} (bounded : i < Arrays.maxLength) :
    (argumentRecord proto call.args).own (Assign.indexKey i) = ((call.args.drop i).head?).map Descriptor.fresh := by
  apply argument_index _ _ bounded
  rw [args.count]
  cases q.method.folds <;> decide

end JsProof.Objects.ArrayCallback
