import Test262ClassElementsKeys
import Test262ClassElementsCalls

/-!
Evaluation uses the class model's declaration, default construction,
private slots, method invocation and generator scheduler. Fresh dense
arrays are represented by their ordered primitive elements.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

def readData (h : Store) (id : ObjectId) (name : String) : Option Objects.Value := do
  let key ← nameKey name
  let obj ← h.node id
  let .data v .. ← obj.own key | none
  return v

theorem through_get {h id name v} (ok : readData h id name = some v)
    (calls : Calls Memory) (fuel : Nat) :
    ∃ key, nameKey name = some key ∧
      Objects.get calls h id key (.object id) (fuel+1) = some (.normal v,h) := by
  unfold readData at ok
  cases parsed : nameKey name with
  | none => rw [parsed] at ok; cases ok
  | some key =>
    rw [parsed] at ok
    change (do
      let obj ← h.node id
      let .data value .. ← obj.own key | none
      return value) = _ at ok
    cases node : h.node id with
    | none => rw [node] at ok; cases ok
    | some obj =>
      rw [node] at ok
      change (do
        let .data value .. ← obj.own key | none
        return value) = _ at ok
      cases prop : obj.own key with
      | none => rw [prop] at ok; cases ok
      | some d =>
        cases d with
        | accessor => rw [prop] at ok; cases ok
        | data =>
          rw [prop] at ok; cases ok
          refine ⟨key,rfl,?_⟩
          rw [Objects.get,search,node]
          simp only [prop]
          rfl

def Subject.invoke (c : Subject) (s : Bool) (name : String) : Invocation :=
  ⟨c.source s,name,none,.undef⟩

def eval (c : Subject) (h : Store) : Scalar → Option (Datum × Store)
  | .field s name => do
    let .field false _ ← c.public s name | none
    let receiver ← bound h (c.source s)
    let .primitive v ← readData h receiver name | none
    return (v,h)
  | .call s name => do
    let .constant _ ← c.public s name | none
    let (.normal v,next) ← Classes.invoke (applyCode 1) h (c.invoke s name) | none
    return (v,next)
  | .resume s name => do
    let .generator _ ← c.public s name | none
    resumeOne h (c.invoke s name)

def evalList (c : Subject) (h : Store) : List Scalar → Option (List Datum × Store)
  | [] => some ([],h)
  | x :: xs => do
    let (v,next) ← eval c h x
    let (values,after) ← evalList c next xs
    return (v :: values,after)

inductive Evaluated (c : Subject) : Store → List Scalar → List Datum → Store → Prop
  | done : Evaluated c h [] [] h
  | step : eval c h x = some (v,next) → Evaluated c next xs vs after →
      Evaluated c h (x :: xs) (v :: vs) after

theorem evalList_iff {c h xs vs after} :
    evalList c h xs = some (vs,after) ↔ Evaluated c h xs vs after := by
  induction xs generalizing vs h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    constructor
    · intro ok
      cases first : eval c h x with
      | none => rw [evalList,first] at ok; cases ok
      | some pair =>
        obtain ⟨v,next⟩ := pair
        rw [evalList,first] at ok
        change (do let (values,out) ← evalList c next xs; return (v :: values,out)) = _ at ok
        cases tail : evalList c next xs with
        | none => rw [tail] at ok; cases ok
        | some pair =>
          obtain ⟨others,out⟩ := pair
          rw [tail] at ok; cases ok
          exact .step first (ih.mp tail)
    · intro ok
      cases ok with
      | step first rest =>
        rename_i v next others
        rw [evalList,first]
        change (do let (values,out) ← evalList c next xs; return (v :: values,out)) = _
        rw [ih.mpr rest]
        rfl

def sample (c : Subject) (h : Store) : Actual → Option (List Datum × Store)
  | .keys s => do
    let receiver ← bound h (c.source s)
    return (← enumerate h receiver true,h)
  | .prototypeNames => do
    let cls ← lookup c.className h.extra.classes
    let .object proto ← readData h cls.ctor "prototype" | none
    guard (proto = cls.proto)
    return (← enumerate h proto false,h)
  | .list values => evalList c h values
  | .vector s name => do
    let .vector first rest ← c.public s name | none
    let receiver ← bound h (c.source s)
    arrayCall h receiver name first rest

def Subject.start (c : Subject) : Option Store := do
  guard (c.checked)
  let (.normal (),h) ← Classes.declare (applyCode 1) Classes.empty c.decl | none
  let (.created,next) ← Classes.observe (applyCode 1) h (.make c.instanceName c.className) | none
  return next

def Subject.Ready (c : Subject) (first : Store) : Prop :=
  c.checked = true ∧ ∃ h,
    Classes.declare (applyCode 1) Classes.empty c.decl = some (.normal (),h) ∧
    Classes.observe (applyCode 1) h (.make c.instanceName c.className) = some (.created,first)

theorem start_iff {c : Subject} {first : Store} : c.start = some first ↔ c.Ready first := by
  constructor
  · intro ok
    rw [Subject.start] at ok
    cases valid : c.checked with
    | false => rw [valid] at ok; cases ok
    | true =>
      refine ⟨valid,?_⟩
      rw [valid] at ok
      change (do
        let (.normal (),h) ← Classes.declare (applyCode 1) Classes.empty c.decl | none
        let (.created,next) ← Classes.observe (applyCode 1) h (.make c.instanceName c.className) | none
        return next) = _ at ok
      cases declared : Classes.declare (applyCode 1) Classes.empty c.decl with
      | none => rw [declared] at ok; cases ok
      | some pair =>
        obtain ⟨out,h⟩ := pair
        rw [declared] at ok
        cases out with
        | typeError | throwValue => cases ok
        | normal u =>
          cases u
          refine ⟨h,rfl,?_⟩
          change (do
            let (.created,next) ← Classes.observe (applyCode 1) h (.make c.instanceName c.className) | none
            return next) = _ at ok
          cases obj : Classes.observe (applyCode 1) h (.make c.instanceName c.className) with
          | none => rw [obj] at ok; cases ok
          | some pair =>
            obtain ⟨event,next⟩ := pair
            rw [obj] at ok
            cases event <;> cases ok
            rfl
  · rintro ⟨valid,h,declared,made⟩
    rw [Subject.start,valid]
    change (do
      let (.normal (),h) ← Classes.declare (applyCode 1) Classes.empty c.decl | none
      let (.created,next) ← Classes.observe (applyCode 1) h (.make c.instanceName c.className) | none
      return next) = _
    rw [declared]
    change (do
      let (.created,next) ← Classes.observe (applyCode 1) h (.make c.instanceName c.className) | none
      return next) = _
    rw [made]; rfl

end JsProof.Test262.Classes.Elements
