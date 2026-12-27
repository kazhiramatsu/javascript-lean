import Test262BindingState

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
A purposefully small environment for the closed fragment. The boundary
rejects shadowing of captured counter names, intrinsics and harness names.
Locals with no value are uninitialized. An abrupt initializer never writes
the destination. Helpers are straight-line closures with no parameters.
-/

def global (s : State) (x : String) : Option Value := lookup x s.globals

def readName (x : String) : Action Value := do
  let s ← snapshot
  match lookup x s.locals with
  | some (some v) => pure v
  | some none => failWith .reference
  | none =>
    match global s x with
    | some v => pure v
    | none =>
      if s.reserved.contains x || (lookup x s.routines).isSome then unsupported
      else failWith .reference

def writeGlobal (x : String) (v : Value) : Action Unit :=
  changeState (fun s => { s.push (.write x v) with globals := (x,v) :: s.globals })

def initLocal (x : String) (v : Value) : Action Unit := do
  require (lookup x (← snapshot).locals).isSome
  changeState (fun s => { s.push (.write x v) with locals := (x,some v) :: s.locals })

def increment (x : String) : Action Value := do
  let s ← snapshot
  require (lookup x s.locals).isNone
  let some (.num n) := global s x | unsupported
  require (decide (n < 9007199254740991))
  let v := Value.num (n+1)
  writeGlobal x v
  pure v

def setTrue (x : String) : Action Value := do
  let s ← snapshot
  require ((lookup x s.locals).isNone && (global s x).isSome)
  writeGlobal x (.flag true)
  return .flag true

def times (x : String) (factor : Nat) : Action Value := do
  let s ← snapshot
  require (lookup x s.locals).isNone
  let some (.num n) := global s x | unsupported
  require (decide (n*factor ≤ 9007199254740991))
  let v := Value.num (n*factor)
  writeGlobal x v
  return v

def atom : Atom → Action Value
  | .const v => pure v
  | .read x => readName x

-- A helper, iterator method or getter is a closure. Looking up a free
-- variable in the caller's parameter environment would give it dynamic
-- scope. Until a closure carries a lexical environment, decline every
-- captured name that could be confused with a local, even inside a TDZ.
def captured : Atom → Action Value
  | .const v => pure v
  | .read x => do
    require (lookup x (← snapshot).locals).isNone
    readName x

theorem captured_shadow {s x value} (h : lookup x s.locals = some value) :
    (captured (.read x)).run s = none := by
  change (require (lookup x s.locals).isNone >>= _).run s = _
  rw [h]
  rfl

theorem captured_clear {s x} (h : lookup x s.locals = none) :
    (captured (.read x)).run s = (readName x).run s := by
  change (require (lookup x s.locals).isNone >>= _).run s = _
  rw [h]
  rfl

inductive Exit where
  | suspended (rest : List Instruction)
  | returned (value : Value)
  deriving Repr

def appendItem (x : String) (value : Value) : Action Unit := do
  let .obj id ← captured (.read x) | unsupported
  let .array vs ← cellAt id | unsupported
  require (decide (vs.length < 4294967295))
  log (.set id (.index vs.length) value)
  changeState (fun s => s.put id (.array (vs ++ [value])))

def runCode : List Instruction → Action Exit
  | [] => pure (.returned .undef)
  | .raise e :: _ => failWith e
  | .finish a :: _ => do return .returned (← captured a)
  | .pause :: rest => do
    log .suspended
    return .suspended rest
  | .setTrue x :: rest => do
    let _ ← setTrue x
    runCode rest
  | .append x v :: rest => do
    appendItem x v
    runCode rest
  | .bump x :: rest => do
    let _ ← increment x
    runCode rest

def straight (code : List Instruction) : Action Value := do
  let .returned v ← runCode code | unsupported
  pure v

def invoke (fn : Routine) : Action Value := do
  log .invoked
  if fn.generator then allocate (.generator (some fn.code)) else straight fn.code

def call (x : String) : Action Value := do
  let s ← snapshot
  require (lookup x s.locals).isNone
  require (global s x).isNone
  invoke (← need (lookup x s.routines))

def readField (id : Nat) (key : Key) : Field → Action Value
  | .data v _ | .fixed v => pure v
  | .accessor none _ | .hiddenSetter _ => pure .undef
  | .accessor (some code) _ | .getter code _ => do
    log (.get id key)
    straight code

def lengthKey := Key.name "length"

def index? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => index? xs n

def property : Value → Key → Action Value
  | .obj id, key => do
    match ← cellAt id with
    | .arguments n =>
      if key = .name "length" then pure (.num n) else unsupported
    | .array vs =>
      match key with
      | .index n => pure ((index? vs n).getD .undef)
      | .name "length" => pure (.num vs.length)
      | _ => unsupported
    | .object fields =>
      match lookup key fields with
      | none => pure .undef
      | some field => readField id key field
    | .callable _ name =>
      if key = .name "name" then pure name else unsupported
    | _ => unsupported
  | .str s, .name "length" => pure (.num s.length)
  | .str s, .index n => pure (((index? s n).map fun x => Value.str [x]).getD .undef)
  | .null, _ | .undef, _ => failWith .typeError
  | _, _ => unsupported

def inferredName (x : String) : Value := .str ((bytes x).map Char.toNat)

def functionValue (kind : FunctionKind) (name : Name) (inferred : String) : Action Value := do
  let v ← match name with
    | .inferred => pure (inferredName inferred)
    | .explicit x => pure (inferredName x)
    | .staticMethod => allocate (.callable .ordinary (inferredName "name"))
  allocate (.callable kind v)

def sequence (f : α → Action β) : List α → Action (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← sequence f xs
    return y :: ys

abbrev Evaluate := String → Expr → Action Value

def evalObject (recur : Evaluate) (items : List (Key × Expr)) : Action Value := do
  let entries ← sequence (fun (k,v) => do
    let x ← recur "" v
    return (k,Field.data x true)) items
  allocate (.object entries)

-- ToPropertyKey with pristine prototypes. A one-element numeric
-- array stringifies to the exact decimal string of its sole element.
def convertedKey : Value → Action Key
  | .symbol id => pure (.symbol id)
  | .num n => pure (.index n)
  | .str s => need (Read.stringKey s)
  | .obj id => do
    let .array [.num n] ← cellAt id | unsupported
    pure (.index n)
  | _ => unsupported

def computedObject (recur : Evaluate) (key value : Expr) (rest : List (Key × Expr)) :
    Action Value := do
  let k ← convertedKey (← recur "" key)
  require (lookup k rest).isNone
  evalObject recur ((k,value) :: rest)

-- Symbols and object references share a monotone supply and have
-- distinct tags. No operation in this grammar reads Symbol.description.
def freshSymbol : Action Value :=
  ⟨fun s => some (.ok (.symbol s.nextId), {s with nextId := s.nextId+1})⟩

theorem symbol_fresh (s : State) :
    s.nextId ≠ s.nextId+1 ∧
    freshSymbol.run s = some (.ok (.symbol s.nextId), {s with nextId := s.nextId+1}) :=
  ⟨Nat.ne_of_lt (Nat.lt_succ_self _),rfl⟩

def eval : Nat → Evaluate
  | 0, _, _ => unsupported
  | _+1, _, .atom x => atom x
  | _+1, _, .invoke x => call x
  | _+1, _, .immediate fn => invoke fn
  | _+1, _, .bump x => increment x
  | _+1, _, .concat s t => pure (.str (s ++ t))
  | _+1, _, .setTrue x => setTrue x
  | _+1, _, .times x n => times x n
  | _+1, _, .readProperty x k => do property (← readName x) k
  | _+1, _, .inEmpty _ => do
    let _ ← allocate (.object [])
    return .flag false
  | _+1, _, .freshSymbol => freshSymbol
  | _+1, _, .hiddenSetter k set => allocate (.object [(k,.hiddenSetter set)])
  | _+1, _, .accessor k get set => allocate (.object [(k,.accessor get set)])
  | n+1, _, .computedFirst k v rest => computedObject (eval n) k v rest
  | _+1, name, .literal k n => functionValue k n name
  | _+1, _, .getter k code enumerable => allocate (.object [(k,.getter code enumerable)])
  | fuel+1, _, .array xs => do allocate (.array (← sequence (eval fuel "") xs))
  | fuel+1, _, .object fields => evalObject (eval fuel) fields

def expression := eval 16

theorem uninitialized {s : State} {x} (h : lookup x s.locals = some none) :
    (readName x).run s = some (.error .reference, s.push (.interrupt .reference)) := by
  change (match lookup x s.locals with
    | some (some v) => (pure v : Action Value)
    | some none => failWith .reference
    | none => match global s x with
      | some v => pure v
      | none => if s.reserved.contains x || (lookup x s.routines).isSome then unsupported else failWith .reference).run s = _
  rw [h]
  rfl

theorem initialized {s x v t} (h : (initLocal x v).run s = some (.ok (), t)) :
    (readName x).run t = some (.ok v,t) ∧ t.heap = s.heap ∧
    t.history = .write x v :: s.history := by
  cases present : lookup x s.locals with
  | none =>
    have gone : (initLocal x v).run s = none := by
      change (require (lookup x s.locals).isSome >>= _).run s = _
      rw [present]
      rfl
    rw [gone] at h
    cases h
  | some old =>
    have init : (initLocal x v).run s =
        some (.ok (), { s.push (.write x v) with locals := (x,some v) :: s.locals }) := by
      change (require (lookup x s.locals).isSome >>= _).run s = _
      rw [present]
      rfl
    cases Option.some.inj (init.symm.trans h)
    refine ⟨?_, rfl, rfl⟩
    simp only [readName, Bind.bind, Action.bind, snapshot, lookup_here]
    rfl

theorem throw_before_rest (e : Error) (rest : List Instruction) (s : State) :
    (runCode (.raise e :: rest)).run s = some (.error e,s.push (.interrupt e)) := rfl

theorem generator_deferred (code : List Instruction) (s : State) :
    (invoke ⟨true, code⟩).run s =
      some (.ok (.obj s.nextId), (s.push .invoked).allocate (.generator (some code))) := rfl

theorem getter_throws (id : Nat) (key : Key) (e : Error) (more : List Instruction) (b : Bool) (s : State) :
    (readField id key (.getter (.raise e :: more) b)).run s =
      some (.error e, (s.push (.get id key)).push (.interrupt e)) := rfl

end JsProof.Test262.Destructuring
