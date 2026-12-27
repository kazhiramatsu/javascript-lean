import Test262BindingLaws

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
Assignment patterns, ECMA-262 §§6.2.5, 13.15.5, 14.7.5. Bindings
already exist at the point of a write. A previously unresolved name
requires the strictness of the *effective* Script. Closures and helper
functions retain the restrictions of the shared binding fragment.
-/

inductive Modes where
  | both | sloppy | strict
  deriving Repr, DecidableEq, Lean.ToExpr

def Modes.includes (m : Modes) (strict : Bool) : Bool :=
  match m with
  | .both => true
  | .sloppy => !strict
  | .strict => strict

inductive Statement where
  | assign (result : Option String)
  | forOf
  deriving Repr, Lean.ToExpr

-- A var without an initializer creates a binding during declaration
-- instantiation. It performs no write if that name is already bound.
inductive Preparation where
  | reserve (x : String)
  | iterator (x : String) (next : Next) (code : ReturnCode)
  | getter (x : String) (k : Property) (code : List Instruction) (enumerable : Bool)
  | action (s : Setup)
  | mutableLocal (x : String) (value : Expr)
  | assign (x : String) (rhs : Expr)
  | initializeSetter (x : String) (k : Key) (v : Value)
  | define (x : String) (key : Key) (v : Value)
  deriving Repr, Lean.ToExpr

inductive Observation where
  | basic (t : Test)
  | name (x : String) (expected : Values.Text)
  | missing (x : String) (k : Key)
  | data (x : String) (k : Key) (v : Option Value)
  | typeObject (x : String)
  | chain (x : String) (k : Key) (j : Key) (expected : Atom)
  | truthy (x : String) (k : Key)
  | coerced (x : String)
  | ownNames (destination source : String)
  | keysLength (source : String) (n : Nat)
  | falsy (x : String)
  | instance (x : String)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : List Preparation
  statement : Statement
  target : Pattern
  argument : Expr
  body : List Observation := []
  following : List Observation := []
  expected : Option Error := none
  after : List Observation := []
  -- The last declaration remains uninitialized until after the checks.
  pending : Option String := none
  sloppyOnly : Bool := false
  deriving Repr, Lean.ToExpr

inductive Reference where
  | mutable (x : String)
  | member (base : Value) (key : Key) (strict : Bool)
  | immutable
  | uninitialized
  | unresolved (x : String) (strict : Bool)
  deriving Repr

-- In this grammar local slots are reserved for const and for a trailing
-- lexical declaration in its temporal dead zone. A var binding and a
-- property created by sloppy PutValue are stored on the global object.
def reference (s : State) (strict : Bool) (x : String) : Option Reference :=
  match lookup x s.locals with
  | some none => some .uninitialized
  | some (some _) => some .immutable
  | none =>
    if (global s x).isSome then some (.mutable x)
    else if (lookup x s.routines).isSome || s.reserved.contains x then none
    else some (.unresolved x strict)

def resolve (strict : Bool) (x : String) : Action Reference := do
  need (reference (← snapshot) strict x)

def invokeSetter (strict : Bool) (v : Value) : Setter → Action Unit
  | .raise e => failWith e
  | .capture x => do
    match ← resolve strict x with
    | .mutable x | .unresolved x false => writeGlobal x v
    | .immutable => failWith .typeError
    | .uninitialized | .unresolved _ true => failWith .reference
    | .member .. => unsupported

def replace (key : Key) (value : Value) : Fields → Fields
  | [] => [(key,.data value true)]
  | (k,f) :: more =>
    if key = k then (key,.data value true) :: more else (k,f) :: replace key value more

-- No getter call occurs when putting a value. Own data properties made
-- by object literals are writable. The defineProperty fragment supplies
-- only read-only data. Missing keys here exclude inherited properties.
def update (strict : Bool) (id : Nat) (key : Key) (v : Value) (fields : Fields) : Action Unit := do
  log (.set id key v)
  match lookup key fields with
  | some (.accessor _ setter) | some (.hiddenSetter setter) => invokeSetter strict v setter
  | some (.data _ true) | none =>
    changeState (fun s => s.put id (.object (replace key v fields)))
  | _ => if strict then failWith .typeError else pure ()

def setProperty (strict : Bool) (base : Value) (k : Key) (v : Value) : Action Unit := do
  let .obj id := base | unsupported
  let .object fields ← cellAt id | unsupported
  update strict id k v fields

theorem updated {key : Key} (v : Value) (fields : Fields) :
    lookup key (replace key v fields) = some (.data v true) := by
  induction fields with
  | nil => exact lookup_here _ _ _
  | cons pair more ih =>
    obtain ⟨k,f⟩ := pair
    rw [replace]
    by_cases same : key = k
    · rw [ite_eq_left same, lookup_here]
    · rw [ite_eq_right same, lookup_there same, ih]

theorem untouched {key other : Key} (hne : other ≠ key) (v : Value) (fields : Fields) :
    lookup other (replace key v fields) = lookup other fields := by
  induction fields with
  | nil => exact lookup_there hne _ _
  | cons pair more ih =>
    obtain ⟨k,f⟩ := pair
    rw [replace]
    by_cases same : key = k
    · subst k
      rw [ite_eq_left rfl,lookup_there hne,lookup_there hne]
    · rw [ite_eq_right same]
      by_cases selected : other = k
      · subst k
        rw [lookup_here, lookup_here]
      · rw [lookup_there selected,lookup_there selected,ih]

theorem setter_no_get {k fields getter setter}
    (has : lookup k fields = some (.accessor getter setter)) (id strict v s) :
    (update strict id k v fields).run s =
      (invokeSetter strict v setter).run (s.push (.set id k v)) := by
  rw [update,has]
  rfl

theorem setter_throws {k fields getter e}
    (has : lookup k fields = some (.accessor getter (.raise e))) (id strict v s) :
    (update strict id k v fields).run s =
      some (.error e,(s.push (.set id k v)).push (.interrupt e)) := by
  rw [setter_no_get has]
  rfl

theorem setter_captures {k fields getter x id strict v s}
    (has : lookup k fields = some (.accessor getter (.capture x)))
    (dest : reference s strict x = some (.mutable x)) :
    (update strict id k v fields).run s =
      (writeGlobal x v).run (s.push (.set id k v)) := by
  rw [setter_no_get has,invokeSetter]
  have saved : (resolve strict x).run (s.push (.set id k v)) =
      some (.ok (.mutable x),s.push (.set id k v)) := by
    change (need (reference s strict x)).run _ = _
    rw [dest]
    rfl
  rw [normal_bind saved]

def put (v : Value) : Reference → Action Unit
  | .mutable x | .unresolved x false => writeGlobal x v
  | .unresolved _ true | .uninitialized => failWith .reference
  | .immutable => failWith .typeError
  | .member base key strict => setProperty strict base key v

theorem strict_unresolved (x : String) (v : Value) (s : State) :
    (put v (.unresolved x true)).run s =
      some (.error .reference, s.push (.interrupt .reference)) := rfl

theorem sloppy_creates (x : String) (v : Value) (s : State) :
    (put v (.unresolved x false)).run s =
      some (.ok (), {s.push (.write x v) with globals := (x,v) :: s.globals}) := rfl

theorem failed_write_preserves (v : Value) (s : State) :
    (put v .immutable).run s = some (.error .typeError, s.push (.interrupt .typeError)) ∧
    (put v .uninitialized).run s = some (.error .reference, s.push (.interrupt .reference)) :=
  ⟨rfl,rfl⟩

theorem write_visible {x s v t} (h : (put v (.mutable x)).run s = some (.ok (),t)) :
    global t x = some v ∧ t.heap = s.heap ∧ t.history = .write x v :: s.history := by
  cases h
  exact ⟨lookup_here _ _ _,rfl,rfl⟩

theorem write_frame {x y s v t} (other : y ≠ x)
    (h : (put v (.mutable x)).run s = some (.ok (),t)) : global t y = global s y := by
  cases h
  exact lookup_there other _ _

end JsProof.Test262.Destructuring.Write
