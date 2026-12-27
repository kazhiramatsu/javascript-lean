import Test262FieldEnvironment

/-!
ECMA-262 DefineField with pure initializers and ordinary, extensible
receivers. A public field defines an own data property even if its name
already occurs on the prototype. The method pass precedes static fields.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def allowed (o : Object) (key : Key) : Bool :=
  match o.own key with
  | none => o.extensible
  | some d => d.configurable

def create (h : Store) (id : ObjectId) (key : Key) (value : Objects.Value) : Option Store := do
  let o ← h.node id
  if allowed o key then some (h.setNode id (o.put key (.fresh value))) else none

theorem created {h id key value after} (ok : create h id key value = some after) :
    ∃ before updated, h.node id = some before ∧ allowed before key = true ∧
      after.node id = some updated ∧ updated.own key = some (.fresh value) ∧
      updated.prototype = before.prototype ∧ after.extra = h.extra ∧
      (∀ other, other ≠ key → updated.own other = before.own other) ∧
      (∀ j, j ≠ id → after.node j = h.node j) := by
  rw [create] at ok
  obtain ⟨o,node,next⟩ := splitBind ok
  change (if allowed o key then some (h.setNode id (o.put key (.fresh value))) else none) =
    some after at next
  split at next
  · rename_i valid; cases next
    exact ⟨o,_,node,valid,Heap.node_setNode node _,o.own_put _ _,rfl,rfl,
      fun _ ne => o.own_put_other ne _,fun _ ne => h.node_setNode_other ne _⟩
  · cases next

theorem ignores_inherited {h : Store} {id o key} (node : h.node id = some o)
    (missing : o.own key = none) (openReceiver : o.extensible = true) (v : Objects.Value) :
    create h id key v = some (h.setNode id (o.put key (.fresh v))) := by
  rw [create,node]
  change (if allowed o key then some _ else none) = _
  rw [allowed,missing]
  exact ite_eq_left openReceiver

def applyFields (flag : Bool) (id : ObjectId) (h : Store) : List Resolved → Option Store
  | [] => some h
  | head :: rest =>
    if head.isStatic = flag then do
      let next ← create h id head.key head.value
      applyFields flag id next rest
    else applyFields flag id h rest

inductive Initializes (flag : Bool) (id : ObjectId) : Store → List Resolved → Store → Prop
  | done : Initializes flag id h [] h
  | skip : x.isStatic ≠ flag → Initializes flag id h xs after →
      Initializes flag id h (x :: xs) after
  | field : x.isStatic = flag → create h id x.key x.value = some next →
      Initializes flag id next xs after → Initializes flag id h (x :: xs) after

theorem initialize_iff {flag id h xs after} :
    applyFields flag id h xs = some after ↔ Initializes flag id h xs after := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro done; cases done; exact .done
    · intro done; cases done; rfl
  | cons x xs ih =>
    constructor
    · intro ok
      rw [applyFields] at ok
      split at ok
      · rename_i equal
        obtain ⟨_,applied,done⟩ := splitBind ok
        exact .field equal applied (ih.mp done)
      · rename_i neq; exact .skip neq (ih.mp ok)
    · intro run
      cases run with
      | skip diff more => rw [applyFields,ite_eq_right diff]; exact ih.mpr more
      | field same applied more =>
        rw [applyFields,ite_eq_left same,applied]
        exact ih.mpr more

theorem Initializes.preserves {flag id h xs after}
    (run : Initializes flag id h xs after) :
    after.extra = h.extra ∧ (∀ j, j ≠ id → after.node j = h.node j) := by
  induction run with
  | done => exact ⟨rfl,fun _ _ => rfl⟩
  | skip _ _ ih => exact ih
  | field _ applied _ ih =>
    obtain ⟨_,_,_,_,_,_,_,same,_,other⟩ := created applied
    exact ⟨ih.1.trans same,fun j ne => (ih.2 j ne).trans (other j ne)⟩

def remember (h : Store) (name : String) (id : ObjectId) : Store :=
  {h with extra := {h.extra with locals := (name,id) :: h.extra.locals}}

def instantiate (env : Env) (cls : String) (h : Store) (items : List Resolved) :
    Option String → Option Store
  | none => some h
  | some name => do
    guard (lookup name env = none)
    let (.normal id,next) ← Classes.construct (applyCode 1) h cls | none
    let final ← applyFields false id next items
    return remember final name id

inductive Instantiated (env : Env) (cls : String) (h : Store) (items : List Resolved) :
    Option String → Store → Prop
  | skip : Instantiated env cls h items none h
  | make {id : ObjectId} : lookup name env = none →
      Classes.construct (applyCode 1) h cls = some (.normal id,next) →
      Initializes false id next items final →
      Instantiated env cls h items (some name) (remember final name id)

theorem instantiated {env cls h items name final}
    (ok : instantiate env cls h items name = some final) :
    Instantiated env cls h items name final := by
  cases name with
  | none => cases ok; exact .skip
  | some varName =>
    rw [instantiate] at ok
    cases available : lookup varName env with
    | some => rw [available] at ok; cases ok
    | none =>
      rw [available] at ok
      change (do
        let (.normal id,next) ← Classes.construct (applyCode 1) h cls | none
        let ending ← applyFields false id next items
        return remember ending varName id) = some final at ok
      obtain ⟨⟨out,next⟩,made,ok⟩ := splitBind ok
      cases out with
      | typeError | throwValue => cases ok
      | normal id =>
        change (do let ending ← applyFields false id next items
                   return remember ending varName id) = some final at ok
        obtain ⟨ending,done,ok⟩ := splitBind ok
        cases ok
        exact .make available made (initialize_iff.mp done)

def Subject.start (s : Subject) : Option (Env × Store) := do
  guard s.decl.checked
  let (env,h) ← bindings [] empty s.pre
  let fields ← resolveAll env s.fields
  let (.normal (),defined) ← Classes.declare (applyCode 1) h s.decl | none
  let cls ← lookup s.cls defined.extra.classes
  let ready ← applyFields true cls.ctor defined fields
  let result ← instantiate env s.cls ready fields s.localVar
  return (env,result)

def Subject.Ready (s : Subject) (env : Env) (after : Store) : Prop :=
  s.decl.checked = true ∧ Bounded env ∧
    ∃ h fields defined cls ready,
      bindings [] empty s.pre = some (env,h) ∧ Resolution env s.fields fields ∧
      Classes.declare (applyCode 1) h s.decl = some (.normal (),defined) ∧
      lookup s.cls defined.extra.classes = some cls ∧
      Initializes true cls.ctor defined fields ready ∧
      Instantiated env s.cls ready fields s.localVar after

theorem Subject.ready {s : Subject} {env after}
    (ok : s.start = some (env,after)) : s.Ready env after := by
  rw [start] at ok
  cases checked : s.decl.checked with
  | false => rw [checked] at ok; cases ok
  | true =>
    rw [checked] at ok
    change (do
      let (names,h) ← bindings [] empty s.pre
      let fields ← resolveAll names s.fields
      let (.normal (),defined) ← Classes.declare (applyCode 1) h s.decl | none
      let cls ← lookup s.cls defined.extra.classes
      let ready ← applyFields true cls.ctor defined fields
      let result ← instantiate names s.cls ready fields s.localVar
      return (names,result)) = some (env,after) at ok
    obtain ⟨⟨names,h⟩,vars,ok⟩ := splitBind ok
    obtain ⟨fields,keys,ok⟩ := splitBind ok
    obtain ⟨⟨out,defined⟩,made,ok⟩ := splitBind ok
    cases out with
    | typeError | throwValue => cases ok
    | normal result =>
      cases result
      change (do
        let cls ← lookup s.cls defined.extra.classes
        let ready ← applyFields true cls.ctor defined fields
        let result ← instantiate names s.cls ready fields s.localVar
        return (names,result)) = some (env,after) at ok
      obtain ⟨cls,found,ok⟩ := splitBind ok
      obtain ⟨ready,statics,ok⟩ := splitBind ok
      obtain ⟨result,created,ok⟩ := splitBind ok
      cases ok
      exact ⟨checked,bounded_bindings vars (fun _ _ h => by cases h),
        h,fields,defined,cls,ready,vars,resolution keys,made,found,initialize_iff.mp statics,
        instantiated created⟩
end JsProof.Test262.Classes.Fields
