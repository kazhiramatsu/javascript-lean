import Test262ThrowTypeSyntax
import ObjectDefineOwn
import Test262ArgumentsMethods

/-!
ECMA-262 2025 §§9.3.2, 10.2.4, 10.4.4.6. CreateIntrinsics
uses a shared realm identity. The diagnostic layout can instead
represent four distinct accessor functions. Only the specification
layout is used by source certificates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

abbrev Accessors := Name → Side → ObjectId

def thrower := 2
def iterator := 7
def proto := 0
def parent := 1

def standard (id : ObjectId) : Accessors := fun _ _ => id

def splitLayout : Accessors
  | .caller,.getter => 3
  | .caller,.setter => 4
  | .arguments,.getter => 5
  | .arguments,.setter => 6

def pair (layout : Accessors) (k : Name) : Descriptor :=
  .accessor (some (layout k .getter)) (some (layout k .setter)) false true

def addRestricted (o : Object) (layout : Accessors) :=
  (o.put Name.caller.key (pair layout .caller)).put Name.arguments.key (pair layout .arguments)

def accessor (s : Side) : Descriptor → Option ObjectId
  | .data .. => none
  | .accessor getterId setterId .. => match s with
    | .getter => getterId
    | .setter => setterId

def selected (o : Object) (layout : Accessors) (k : Name) (s : Side) : Option ObjectId := do
  accessor s (← (addRestricted o layout).own k.key)

theorem installed (o : Object) (layout : Accessors) (k : Name) :
    (addRestricted o layout).own k.key = some (pair layout k) := by
  cases k with
  | caller =>
    rw [addRestricted,Object.own_put_other _ (show Name.caller.key ≠ Name.arguments.key by decide)]
    exact Object.own_put ..
  | arguments => exact Object.own_put ..

theorem picked (o : Object) (layout : Accessors) (k : Name) (s : Side) :
    selected o layout k s = some (layout k s) := by
  rw [selected,installed]
  cases s <;> rfl

theorem shared (a b : Object) (id : ObjectId) (k l : Name) (s t : Side) :
    selected a (standard id) k s = selected b (standard id) l t := by
  rw [picked,picked]; rfl

theorem distinct_layout (o : Object) :
    selected o splitLayout .caller .getter ≠ selected o splitLayout .caller .setter ∧
    selected o splitLayout .arguments .getter ≠ selected o splitLayout .arguments .setter ∧
    selected o splitLayout .caller .getter ≠ selected o splitLayout .arguments .getter := by
  rw [picked,picked,picked,picked]
  decide

theorem add_fresh {o : Object} {k : Key} (d : Descriptor)
    (extensible : o.extensible = true) (missing : o.own k = none) :
    Objects.Properties.Applied o k (Objects.Properties.Fields.full d) (o.put k d) := by
  refine ⟨d,?_,?_⟩
  · rw [missing]
    exact ⟨Objects.Properties.full_valid d,extensible,Objects.Properties.full_complete d⟩
  · rw [Objects.Properties.install,missing]
    rfl

theorem initialized {o : Object} (id : ObjectId)
    (openObject : o.extensible = true) (noCaller : o.own Name.caller.key = none)
    (noArguments : o.own Name.arguments.key = none) :
    let d := Descriptor.accessor (some id) (some id) false true
    ∃ t, Objects.Properties.Applied o Name.caller.key (Objects.Properties.Fields.full d) t ∧
      Objects.Properties.Applied t Name.arguments.key (Objects.Properties.Fields.full d)
        (addRestricted o (standard id)) := by
  let d := Descriptor.accessor (some id) (some id) false true
  refine ⟨_,add_fresh d openObject noCaller,add_fresh d openObject ?_⟩
  rw [Object.own_put_other _ (show Name.arguments.key ≠ Name.caller.key by decide)]
  exact noArguments

def strictArguments (id : ObjectId) :=
  ArgumentScripts.withMethods true (Arguments.visible parent []) id iterator

def calleeGetter (id : ObjectId) : Option ObjectId := do
  accessor .getter (← (strictArguments id).own ArgumentScripts.calleeKey)

theorem callee_getter (id : ObjectId) : calleeGetter id = some id := by
  rw [calleeGetter,strictArguments,ArgumentScripts.own_callee]
  rfl

theorem same_realm (id : ObjectId) (o : Object) (k : Name) (s : Side) :
    selected o (standard id) k s = calleeGetter id := by
  rw [picked,callee_getter]; rfl

-- Project wellKnownIntrinsicObjects.js to just the tested record.
-- Its value is obtained through an unmapped strict arguments object
-- when string compilation succeeds, or is undefined when it fails.
structure Entry where
  name : Text
  value : V

def target (id : ObjectId) (available : Bool) : Entry :=
  ⟨intrinsicName,if available then ((calleeGetter id).map Objects.Value.object).getD .undef
    else .undef⟩

def selectEntry : List Entry → V → V
  | [],v => v
  | e::rest,v => selectEntry rest (if e.name = intrinsicName then e.value else v)

theorem no_match (xs : List Entry) (noneFound : ∀ e ∈ xs, e.name ≠ intrinsicName)
    (ys : List Entry) (v : V) :
    selectEntry (xs ++ ys) v = selectEntry ys v := by
  induction xs generalizing v with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,selectEntry,ite_eq_right (noneFound e (.head _))]
    exact ih (fun r mem => noneFound r (.tail _ mem)) v

theorem registry_projection (id : ObjectId) (available : Bool) (xs ys : List Entry)
    (left : ∀ e ∈ xs, e.name ≠ intrinsicName) (right : ∀ e ∈ ys, e.name ≠ intrinsicName) :
    selectEntry (xs ++ target id available :: ys) .undef =
      if available then .object id else .undef := by
  rw [no_match xs left,selectEntry]
  have tail (v : V) : selectEntry ys v = v := by
    have eq := no_match ys right [] v
    rw [List.append_nil] at eq
    exact eq
  rw [tail]
  change (if intrinsicName = intrinsicName then (target id available).value else _) = _
  rw [ite_eq_left rfl,target,callee_getter]; rfl
end JsProof.Test262.ThrowType
