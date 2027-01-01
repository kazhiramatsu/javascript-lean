import FlowDataViewReflectAllocate

/-!
The observational profile checks an inherited constructor, a
prototype, and (where requested) the live length in the completed
heap. It projects the constructor value from [[Get]] and makes no
claim about the hypothetical successor of an arbitrary such read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewReflectComposition
open Objects Objects.DataViews Objects.DataViews.Construction Flow.Linear DataViewConstruct
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
variable {p : DataViewConstruct.Program} {h t : State} {resource strict host : Bool}
  {out : Except Fault Construction.View}


def inherited (p : DataViewConstruct.Program) (resource : Bool)
    (v : Construction.View) (ctor : Bool) : Code State Bool :=
  (query p resource v.created.object ctorKey 3).bind fun
    | some (.normal (.object id),_) => .done (decide (id = chosenCtor ctor))
    | _ => .done false

theorem inherited_eq (p : DataViewConstruct.Program) (resource : Bool)
    (v : Construction.View) (ctor : Bool) (h : State) :
    effect (inherited p resource v ctor) h = some (constructorRead p resource h v ctor,h) := by
  rw [inherited,Flow.Linear.sequence,query_eq,constructorRead]
  dsimp only [Bind.bind,Option.bind]
  cases Objects.get (dispatch p resource) h v.created.object ctorKey (.object v.created.object) 3 with
  | none => rfl
  | some pair =>
    obtain ⟨result,heap⟩ := pair
    cases result with
    | throwValue | typeError => rfl
    | normal x => cases x <;> rfl

def liveLength (v : Construction.View) (n : Option Nat) : Code State Bool :=
  .read fun h =>
    if prototypeRead h v false then
      match expectedSize h n with
      | none => .done false
      | some i => .read fun t =>
        match DataViews.get (slots v) (DataViewConstruct.observe t) (.object v.created.object) .byteLength with
        | .error _ => .done false
        | .ok x => .done (decide (x = .primitive (.number (Values.Number.ofNat i))))
    else .done false

theorem live_eq (v : Construction.View) (n : Option Nat) (h : State) :
    effect (liveLength v n) h = some (byteLength h v n,h) := by
  rw [liveLength,effect,byteLength]
  cases prototypeRead h v false with
  | false => rfl
  | true =>
    cases expectedSize h n with
    | none => rfl
    | some i =>
      rw [ite_eq_left rfl]
      dsimp only
      rw [effect]
      cases DataViews.get (slots v) (DataViewConstruct.observe h) (.object v.created.object)
        .byteLength <;> rfl

def inspect (p : DataViewConstruct.Program) (resource : Bool)
    (x : Except Fault Construction.View) : Code State Bool :=
  match p.expected with
  | .captured => .read fun h => .done (caught (x,h))
  | .thrown name =>
    match x with
    | .ok _ => .done false
    | .error fault => .done (decide (errorName fault = some name))
  | .prototype ctor proto =>
    match x with
    | .error _ => .done false
    | .ok v => (inherited p resource v ctor).bind fun yes =>
      if yes then .read fun h => .done (prototypeRead h v proto) else .done false
  | .length ctor n =>
    match x with
    | .error _ => .done false
    | .ok v => (inherited p resource v ctor).bind fun yes =>
      if yes then liveLength v n else .done false

theorem inspect_eq (p : DataViewConstruct.Program) (resource : Bool)
    (x : Except Fault Construction.View) (h : State) :
    effect (inspect p resource x) h = some (assertion p resource (x,h),h) := by
  rw [inspect,assertion]
  cases p.expected with
  | captured => rfl
  | thrown => cases x <;> rfl
  | prototype ctor proto =>
    cases x with
    | error => rfl
    | ok v =>
      dsimp only
      rw [Flow.Linear.sequence,inherited_eq]
      cases constructorRead p resource h v ctor <;> rfl
  | length ctor n =>
    cases x with
    | error => rfl
    | ok v =>
      dsimp only
      rw [Flow.Linear.sequence,inherited_eq]
      cases constructorRead p resource h v ctor with
      | false => rfl
      | true => exact live_eq v n h

end JsProof.Test262.DataViewReflectComposition
