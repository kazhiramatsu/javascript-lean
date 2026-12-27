import Test262BindingEffects

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
ECMA-262 §§7.4, 14.3.3, 27.5. IteratorStepValue, elision, and
IteratorClose are distinct operations. A next/done/value failure marks
the iterator done. A failure in a subsequent initializer leaves it open.
The finite generator has no catch, return expression or finally block on
a yield path. Closing it skips all remaining instructions.
-/
open JsProof.Values

inductive Cursor where
  | done
  | array (values : List Value)
  | generator (id : Nat)
  | custom (step : Next) (onReturn : ReturnMethod)
  deriving Repr

def truth : Value → Bool
  | .undef | .null => false
  | .flag b => b
  | .num n => n != 0
  | .str s => !s.isEmpty
  | .obj _ => true

-- A string iterator advances by Unicode code points, not code units.
def textItems : Text → List Value
  | [] => []
  | [a] => [.str [a]]
  | a :: b :: tail =>
    if 55296 ≤ a && a ≤ 56319 && 56320 ≤ b && b ≤ 57343 then
      .str [a,b] :: textItems tail
    else .str [a] :: textItems (b :: tail)

def valuesOf (xs : List Value) : List (Nat × Yield) → List Value
  | [] => []
  | (minimum, item) :: rest =>
    if minimum < xs.length then
      let value := match item with
        | .constant v => v
        | .atIndex i => (index? xs i).getD .undef
      value :: valuesOf xs rest
    else valuesOf xs rest

def arrayCursor (xs : List Value) : ArrayMethod → Action Cursor
  | .standard => pure (.array xs)
  | .deleted => failWith .typeError
  | .replaced code => pure (.array (valuesOf xs code))

def acquire (v : Value) : Action Cursor := do
  log .acquire
  match v with
  | .obj id =>
    match ← cellAt id with
    | .array vs => arrayCursor vs (← snapshot).arrayMethod
    | .generator _ => pure (.generator id)
    | .iterable (.raise e) => failWith e
    | .iterable (.create step close) => pure (.custom step close)
    | _ => failWith .typeError
  | .str value => pure (.array (textItems value))
  | _ => failWith .typeError

def resume (id : Nat) : Action Bool := do
  let .generator code ← cellAt id | unsupported
  match code with
  | none => pure false
  | some pending =>
    -- Mark completed before running user code. The restricted body cannot
    -- reenter, and only a successful yield reopens the generator.
    changeState (fun s => s.put id (.generator none))
    match ← runCode pending with
    | .returned _ => pure false
    | .suspended rest =>
      changeState (fun s => s.put id (.generator (some rest)))
      pure true

def advanceGenerator (x : String) : Action Unit := do
  let .obj id ← readName x | unsupported
  let _ ← resume id
  pure ()

def userStep (readValue : Bool) : Next → Action (Option Value)
  | .raise e => failWith e
  | .pair done v => do
    let pairValue ← captured v
    if done then return none
    return some (if readValue then pairValue else .undef)
  | .result x => do
    let v ← captured (.read x)
    let .obj id := v | failWith .typeError
    let .object _ ← cellAt id | unsupported
    if truth (← property v (.name "done")) then return none
    if readValue then return some (← property v (.name "value"))
    return some .undef

abbrev NextItem := Option (Value × Cursor)

def step (readValue : Bool) : Cursor → Action NextItem
  | .done => pure none
  | .array xs => do
    log (.step readValue)
    match xs with
    | [] => pure none
    | v :: rest => pure (some (if readValue then v else .undef, .array rest))
  | .generator id => do
    log (.step readValue)
    if ← resume id then return some (.undef, .generator id)
    return none
  | .custom next close => do
    log (.step readValue)
    let some value ← userStep readValue next | return none
    pure (some (value, .custom next close))

def returnCall : ReturnMethod → Action Unit
  | .absent => pure ()
  | .count x => do let _ ← increment x
  | .raise e => failWith e
  | .invalid => failWith .typeError

def close : Cursor → Action Unit
  | .done => pure ()
  | .array _ => log .close
  | .generator id => do
    log .close
    changeState (fun s => s.put id (.generator none))
  | .custom _ method => do
    log .close
    returnCall method

-- IteratorClose must still run the return method under a pending throw.
-- Its own exception then has lower priority. A missing transition stays
-- unknown even if a pending throw already determines the error kind.
def settle (c : Cursor) (prior : Except Error Unit) : Action Unit :=
  ⟨fun s => match (close c).run s with
    | none => none
    | some (outcome,t) =>
      let result := match prior with | .error e => .error e | .ok () => outcome
      some (result, t)⟩

def protect (c : Cursor) (body later : Action Unit) : Action Unit :=
  ⟨fun s => match body.run s with
    | none => none
    | some (.ok (), t) => later.run t
    | some (.error e, t) => (settle c (.error e)).run t⟩

-- The bound can only decline a proof. An exhausted bound never creates
-- a done step or a partial rest array.
def collect : Nat → Cursor → Action (List Value)
  | 0, _ => unsupported
  | fuel+1, current => do
    let some (v, next) ← step true current | return []
    let tail ← collect fuel next
    return v :: tail

def restValues (c : Cursor) : Action (List Value) := do
  match c with
  | .array xs => collect (xs.length + 1) c
  | .generator id =>
    let .generator code ← cellAt id | unsupported
    collect ((code.getD []).length + 1) c
  | .done => pure []
  | .custom .. => collect 1 c

theorem prior_error {c s t exit} (h : (close c).run s = some (exit,t)) (e : Error) :
    (settle c (.error e)).run s = some (.error e,t) := by
  simp only [settle, h]

theorem ordinary_close {c s t exit} (h : (close c).run s = some (exit,t)) :
    (settle c (.ok ())).run s = some (exit,t) := by
  simp only [settle, h]

theorem protected_throw {action : Action Unit} {s t u c e outcome}
    (failed : action.run s = some (.error e,t))
    (cleanup : (close c).run t = some (outcome,u)) (later : Action Unit) :
    (protect c action later).run s = some (.error e,u) := by
  simp only [protect, failed]
  exact prior_error cleanup _

theorem array_empty (s : State) (read : Bool) :
    (step read (.array [])).run s = some (.ok none,s.push (.step read)) := rfl

theorem done_fixed (s : State) (read : Bool) :
    (step read .done).run s = some (.ok none,s) ∧ (close .done).run s = some (.ok (),s) :=
  ⟨rfl,rfl⟩

theorem array_yield (s : State) (x : Value) (xs : List Value) :
    (step true (.array (x :: xs))).run s =
      some (.ok (some (x,.array xs)),s.push (.step true)) := rfl

theorem skip_value (s : State) (x : Value) (xs : List Value) :
    (step false (.array (x :: xs))).run s =
      some (.ok (some (.undef,.array xs)),s.push (.step false)) := rfl

theorem next_error (s : State) (v : Bool) (e : Error) (method : ReturnMethod) :
    (step v (.custom (.raise e) method)).run s =
      some (.error e, (s.push (.step v)).push (.interrupt e)) := rfl

theorem generator_close (s : State) (id : Nat) :
    (close (.generator id)).run s =
      some (.ok (), (s.push .close).put id (.generator none)) := rfl

end JsProof.Test262.Destructuring
