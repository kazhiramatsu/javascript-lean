import Test262ClassReturnControl

/-!
ECMA-262 10.2.2, after the body. A return of a non-undefined primitive is
a constructor TypeError even if this is uninitialized. A returned object
wins over this. Undefined or ordinary fall-through consults the final this
binding, after cleanup. Unresolved construction names never enter a body.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

inductive Answer where
  | object (id : ObjectId)
  | exception (why : Why)
  deriving Repr, DecidableEq

def getThis : Option ObjectId → Answer
  | none => .exception .uninitialized
  | some ref => .object ref

def finish (receiver : Option ObjectId) : Exit → Answer
  | .raised why => .exception why
  | .returned (.object id) => .object id
  | .normal | .returned (.primitive .undef) => getThis receiver
  | .returned _ => .exception .primitive

def construct (d : Definition) (s : State) (name : String) : Option (Answer × State) := do
  if name = d.name then
    let some code := d.constructor | none
    let initial ← enter code s
    let (result,after) ← runBody d initial code.steps
    return (finish after.self result,after)
  else
    if upper name && (lookup name s.env.h.extra.classes).isNone then
      return (.exception (.absent name),s)
    none

inductive Constructed (d : Definition) (s : State) (name : String) : Answer → State → Prop where
  | absent : name ≠ d.name → Realm.scriptNames.contains name = false →
      lookup name s.env.h.extra.classes = none →
      Constructed d s name (.exception (.absent name)) s
  | body {code : Constructor} {after : State} :
      name = d.name → d.constructor = some code → enter code s = some initial →
      Reaches d initial code.steps (result,after) →
      Constructed d s name (finish after.self result) after

theorem outside_realm {name} (checked : upper name = true) :
    Realm.scriptNames.contains name = false := by
  rw [upper,Bool.and_eq_true,eligible,Bool.and_eq_true] at checked
  exact Realm.not_global checked.1.1

theorem constructed {d s name answer after}
    (ok : construct d s name = some (answer,after)) :
    Constructed d s name answer after := by
  rw [construct] at ok
  split at ok
  · rename_i same
    cases found : d.constructor with
    | none => rw [found] at ok; cases ok
    | some code =>
      rw [found] at ok
      obtain ⟨initial,first,ok⟩ := splitBind ok
      obtain ⟨⟨result,last⟩,run,ok⟩ := splitBind ok
      cases ok
      exact .body same found first (reaches run)
  · rename_i distinct
    split at ok
    · rename_i condition
      rw [Bool.and_eq_true] at condition
      cases ok
      exact .absent distinct (outside_realm condition.1)
        (Option.isNone_iff_eq_none.mp condition.2)
    · cases ok

def begin (d : Definition) (s : State) : Start → Option State
  | .skip => some s
  | .discard => do
    let (.object _,after) ← construct d s d.name | none
    return after
  | .assign dest => do
    let (.object id,after) ← construct d s d.name | none
    return after.write dest (.value (.object id))
  | .expect expected name => do
    let (.exception why,after) ← construct d s name | none
    after.expected why expected

inductive Started (d : Definition) (s : State) : Start → State → Prop where
  | skip : Started d s .skip s
  | discard {id : ObjectId} : Constructed d s d.name (.object id) after → Started d s .discard after
  | assign {id : ObjectId} {after : State} : Constructed d s d.name (.object id) after →
      Started d s (.assign dest) (after.write dest (.value (.object id)))
  | expect {after : State} : Constructed d s name (.exception why) after →
      why.kind after.env.h = some expected →
      Started d s (.expect expected name) (after.note (.throws expected why))

theorem started {d s start last} (ok : begin d s start = some last) : Started d s start last := by
  cases start with
  | skip => cases ok; exact .skip
  | discard =>
    rw [begin] at ok
    obtain ⟨⟨result,_⟩,ran,ok⟩ := splitBind ok
    cases result with
    | object => cases ok; exact .discard (constructed ran)
    | exception => cases ok
  | assign =>
    rw [begin] at ok
    obtain ⟨⟨result,_⟩,ran,ok⟩ := splitBind ok
    cases result with
    | object => cases ok; exact .assign (constructed ran)
    | exception => cases ok
  | expect =>
    rw [begin] at ok
    obtain ⟨⟨result,_⟩,ran,ok⟩ := splitBind ok
    cases result with
    | object => cases ok
    | exception =>
      obtain ⟨matchError,rfl⟩ := State.matched ok
      exact .expect (constructed ran) matchError

theorem object_overrides (receiver : Option ObjectId) (id : ObjectId) :
    finish receiver (.returned (.object id)) = .object id := rfl

theorem bad_primitive (receiver : Option ObjectId) {v : Datum} (invalid : v ≠ .undef) :
    finish receiver (.returned (.primitive v)) = .exception .primitive := by
  cases v <;> first | rfl | exact False.elim (invalid rfl)

theorem symbol_rejected (receiver : Option ObjectId) (id : SymbolId) :
    finish receiver (.returned (.symbol id)) = .exception .primitive := rfl

theorem no_binding : finish none .normal = .exception .uninitialized ∧
    finish none (.returned .undef) = .exception .uninitialized := ⟨rfl,rfl⟩

theorem bound (id : ObjectId) : finish (some id) .normal = .object id ∧
    finish (some id) (.returned .undef) = .object id := ⟨rfl,rfl⟩
end JsProof.Test262.Classes.Derived
