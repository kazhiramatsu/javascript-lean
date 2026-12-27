import Test262WriteSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
A bare var is instantiated before evaluation. A const gets an initialized,
immutable slot only after its initializer. The names in this fragment all
belong to one Script realm. A pending let has an uninitialized slot and is
therefore distinct from an unresolvable reference even in sloppy code.
-/

def initialVars : List Preparation → List (String × Value)
  | [] => []
  | .reserve x :: more => (x,.undef) :: initialVars more
  | _ :: more => initialVars more

def begin (p : Program) : State :=
  let vars := initialVars p.setup
  -- The existing eval binding is a callable. A bare var declaration
  -- does not change the intrinsic. This fragment cannot invoke it.
  let s : State := if p.sloppyOnly then
      {globals := ("eval",.obj 0) :: vars,
       heap := [(0,.callable .ordinary (inferredName "eval"))],nextId := 1}
    else {globals := vars}
  match p.pending with
  | none => s
  | some x => {s with reserved := [x], locals := [(x,none)]}

def declaration : Preparation → Action Unit
  | .reserve x => do require (!(← snapshot).reserved.contains x)
  | .getter x key code b => do
    let .obj id ← readName x | unsupported
    let .object fields ← cellAt id | unsupported
    let k ← keyOf key
    require (lookup k fields).isNone
    changeState (fun s => s.put id (.object (fields ++ [(k,.getter code b)])))
  | .iterator x next code => do
    let .mutable dest ← resolve true x | unsupported
    writeGlobal dest (← allocate (.iterator next code))
  | .action (.declare x true expr) => do
    install x true expr
    let v ← need (global (← snapshot) x)
    changeState (fun s => {s with locals := (x,some v) :: s.locals})
  | .action action => initial action
  | .mutableLocal x value => install x true value
  | .assign x rhs => do
    let .mutable dest ← resolve true x | unsupported
    writeGlobal dest (← expression x rhs)
  | .initializeSetter x k v => do
    let .obj id ← readName x | unsupported
    let .object fields ← cellAt id | unsupported
    let some (.accessor _ (.capture dest)) := lookup k fields | unsupported
    let .mutable _ ← resolve true dest | unsupported
    update true id k v fields
  | .define x k v => do
    let .obj id ← readName x | unsupported
    let .object entries ← cellAt id | unsupported
    require (lookup k entries).isNone
    changeState (fun s => s.put id (.object (entries ++ [(k, .fixed v)])))

def finish : Option String → Action Unit
  | none => pure ()
  | some x => initLocal x .undef

-- Function objects start with a non-writable, non-enumerable and
-- configurable string-valued name. A class method named "name" has an
-- object value and is excluded. The helper deletes the own property,
-- leaving the empty string inherited from Function.prototype. Subsequent
-- probes of an empty name cannot use this rule.
def verifyName (helpers : Bool) (x : String) (expected : Values.Text) : Action Unit := do
  require (helpers && !expected.isEmpty)
  let .obj id ← readName x | unsupported
  let .callable kind (.str actual) ← cellAt id | unsupported
  checked (decide (actual = expected))
  changeState (fun s => s.put id (.callable kind (.str [])))

def objectFields (x : String) : Action (Nat × Fields) := do
  let .obj id ← readName x | unsupported
  let .object fields ← cellAt id | unsupported
  return (id,fields)

def stringKeys (onlyVisible : Bool) (fields : Fields) : List Value :=
  (ordered fields).filterMap fun (key,field) =>
    if onlyVisible && !field.visible then none else
    match key with
    | .symbol _ => none
    | .name x => some (inferredName x)
    | .index n => some (inferredName (toString n))

def observe (helpers : Bool) : Observation → Action Unit
  | .basic t => test helpers t
  | .name x expected => verifyName helpers x expected
  | .missing x k => do
    let (_,fields) ← objectFields x
    checked (lookup k fields).isNone
  | .data x k v => do
    let (_,fields) ← objectFields x
    let some (.data actual true) := lookup k fields | unsupported
    verify helpers x k (v.getD actual)
  | .typeObject x => do
    let .obj id ← readName x | unsupported
    let .object _ ← cellAt id | unsupported
    checked true
  | .chain x k j rhs => do
    let v ← property (← property (← readName x) k) j
    let expected ← atom rhs
    checked (decide (v = expected))
  | .truthy x k => do checked (truth (← property (← readName x) k))
  | .ownNames dest src => do
    let .mutable x ← resolve true dest | unsupported
    let (_,fields) ← objectFields src
    writeGlobal x (← allocate (.array (stringKeys false fields)))
  | .keysLength src n => do
    let (_,fields) ← objectFields src
    checked (decide ((stringKeys true fields).length = n))
  | .coerced x => do checked (truth (← readName x))
  | .falsy x => do checked (!truth (← readName x))
  | .instance x => do
    let .obj _ ← readName x | unsupported
    checked true

theorem duplicate_var (x : String) (s : State) (h : s.reserved.contains x = false) :
    (declaration (.reserve x)).run s = some (.ok (),s) := by
  change (require (!s.reserved.contains x)).run s = _
  rw [h]
  rfl

theorem no_name_probe (x : String) (expected : Values.Text) (s : State) :
    (verifyName false x expected).run s = none := by rfl

theorem name_checked (x : String) (s : State) {id kind} {expected : Values.Text}
    (present : expected.isEmpty = false)
    (a : (readName x).run s = some (.ok (.obj id),s))
    (b : (cellAt id).run s = some (.ok (.callable kind (.str expected)),s)) :
    (verifyName true x expected).run s =
      some (.ok (), ({s.push .asserted with checks := s.checks+1} : State).put id
        (.callable kind (.str []))) := by
  rw [verifyName, present]
  change (readName x >>= _).run s = _
  rw [normal_bind a]
  change (cellAt id >>= _).run s = _
  rw [normal_bind b]
  change (do checked (decide (expected = expected)); changeState _ : Action Unit).run s = _
  rw [decide_eq_true rfl]
  rfl

end JsProof.Test262.Destructuring.Write
