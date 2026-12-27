import Test262BindingPattern

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
The harness is confined to fresh Script realms. Script declarations,
helpers and immutable intrinsics occupy disjoint names. Local bindings
may be uninitialized while a nested default is evaluated. The early
check for unsupported aliases is separate from the exception channel.
-/
def install (x : String) (lexical : Bool) (expr : Expr) : Action Unit := do
  let s ← snapshot
  require (!s.reserved.contains x && !(s.lexical.contains x) && (lookup x s.routines).isNone)
  if lexical then require (global s x).isNone
  let v ← expression x expr
  writeGlobal x v
  if lexical then changeState (fun u => { u with lexical := x :: u.lexical })

def initial : Setup → Action Unit
  | .declare x lexical expr => install x lexical expr
  | .routine x fn => do
    let s ← snapshot
    require (!s.reserved.contains x && (global s x).isNone && (lookup x s.routines).isNone)
    changeState (fun u => { u with routines := (x, fn) :: u.routines })
  | .iterator x method => do
    let .obj id ← readName x | unsupported
    let .object [] ← cellAt id | unsupported
    changeState (fun s => s.put id (.iterable method))
  | .hidden x name v => do
    let .obj id ← readName x | unsupported
    let .object entries ← cellAt id | unsupported
    require (lookup name entries).isNone
    changeState (fun s => s.put id (.object (entries ++ [(name, .data v false)])))
  | .arrayMethod method => changeState (fun s => { s with arrayMethod := method })
  | .advance x => advanceGenerator x

def commands (f : α → Action Unit) : List α → Action Unit
  | [] => pure ()
  | item :: rest => do f item; commands f rest

def compare (same : Bool) (lhs : Atom) (key : Option Key) (rhs : Atom) : Action Unit := do
  let left ← atom lhs
  let v ← match key with
    | none => pure left
    | some k => property left k
  let right ← atom rhs
  checked (decide (v = right) == same)

-- verifyProperty on an ordinary own data property with all attributes
-- true. Its writable probe restores the value. The configurable probe
-- deletes the property and no restore option is passed in the grammar.
def verify (helpers : Bool) (x : String) (key : Key) (v : Value) : Action Unit := do
  require helpers
  let .obj id ← readName x | unsupported
  let .object entries ← cellAt id | unsupported
  let some (.data old true) := lookup key entries | unsupported
  checked (decide (v = old))
  changeState (fun s => s.put id (.object (entries.filter (fun e => e.1 != key))))

def test (helpers : Bool) : Test → Action Unit
  | .compare same lhs key rhs => compare same lhs key rhs
  | .unresolved x => observeFailure .reference (do let _ ← readName x)
  | .truth x => do checked (decide ((← readName x) = .flag true))
  | .isArray x => do
    let .obj id ← readName x | unsupported
    let .array _ ← cellAt id | unsupported
    checked true
  | .compareArray x expected => do
    let .obj id ← readName x | unsupported
    let .array vs ← cellAt id | unsupported
    let actual ← sequence atom expected
    checked (decide (vs = actual))
  | .property x key v => verify helpers x key v
  | .bump x => do let _ ← increment x
  | .flag x => do
    require (lookup x (← snapshot).locals).isNone
    let .flag _ ← readName x | unsupported
    writeGlobal x (.flag true)
  | .advance x => advanceGenerator x

-- assert checks strict identity with true. Coercion belongs only to
-- explicit operations such as !!x or the done field of an iterator.
theorem assertion_exact {x v s t helpers}
    (read : (readName x).run s = some (.ok v,t)) :
    (test helpers (.truth x)).run s =
      (checked (decide (v = .flag true))).run t := by
  rw [test,normal_bind read]

theorem truthy_rejected {x v s t helpers}
    (read : (readName x).run s = some (.ok v,t)) (bad : v ≠ .flag true) :
    (test helpers (.truth x)).run s = none := by
  rw [assertion_exact read,decide_eq_false bad]
  rfl

def disjoint (s : State) : List String → Bool
  | [] => true
  | x :: xs => (global s x).isNone && (lookup x s.routines).isNone && !(xs.contains x) && disjoint s xs

def isLexical : Site → Bool
  | .declaration b | .forOf b | .loop b _ => b
  | _ => true

def scope (p : Program) : Action Unit := do
  require (disjoint (← snapshot) p.names)
  let initial := if isLexical p.site then none else some Value.undef
  changeState (fun s => { s with locals := p.names.map (fun x => (x,initial)) })

def leaveScope : Action Unit := changeState (fun s => { s with locals := [] })

def enter (site : Site) : Action Unit := do
  match site with
  | .classMethod isStatic isPrivate _ =>
    if !isStatic then log .constructed
    if isPrivate then
      log (.getter isStatic)
      log (.checkedBrand isStatic)
  | _ => pure ()

def invokeSite (site : Site) : Action Unit :=
  match site with
  | .fn _ | .objectMethod .. | .classMethod .. => log .invoked
  | .handler => log .catchValue
  | _ => pure ()

def runBody (helpers : Bool) (p : Program) : Action Unit := do
  log .entered
  commands (test helpers) p.body

-- The ordinary for statement is restricted to a single iteration. Both
-- guard evaluations must witness the taken branch. An unguarded loop in
-- a throws wrapper can only pass by failing before the body.
def loop (helpers : Bool) (p : Program) (counter : Option String) : Action Unit := do
  let some x := counter | unsupported
  let .num 0 ← readName x | unsupported
  runBody helpers p
  let .num n ← readName x | unsupported
  require (decide (1 ≤ n))

-- Only one element is allowed for the outer for-of iterator. For a
-- binding exception, early close happens before it escapes the statement.
def forOf (helpers : Bool) (p : Program) (input : Value) : Action Unit := do
  let iterator ← acquire input
  let some (v, next) ← step true iterator | unsupported
  let body : Action Unit := do
    scope p
    bindValue p.pattern v
    runBody helpers p
  let tail : Action Unit := do
    let .none ← step true next | unsupported
    pure ()
  protect next body tail

def usePattern (helpers : Bool) (p : Program) (v : Value) : Action Unit := do
  invokeSite p.site
  scope p
  bindValue p.pattern v
  match p.site with
  | .loop _ counter => loop helpers p counter
  | _ =>
    if p.site.generator then
      log .suspended
      if !p.resume then return
    runBody helpers p

-- The handler input is the value of a successfully evaluated throw
-- operand. A failure while preparing that value would itself enter the
-- catch block and is outside this grammar's evaluation rules.
def caughtValue (expr : Expr) : Action Value :=
  ⟨fun s => match (expression "" expr).run s with
    | some (.ok v, t) => some (.ok v, t)
    | _ => none⟩

def dispatch (helpers : Bool) (p : Program) : Action Unit := do
  enter p.site
  match p.site with
  | .declaration _ | .loop .. =>
    scope p
    let v ← expression "" p.argument
    bindValue p.pattern v
    match p.site with
    | .loop _ counter => loop helpers p counter
    | _ => runBody helpers p
  | .forOf _ => forOf helpers p (← expression "" p.argument)
  | .handler => usePattern helpers p (← caughtValue p.argument)
  | _ => usePattern helpers p (← expression "" p.argument)

def attempt (helpers : Bool) (p : Program) : Action Unit :=
  match p.expected with
  | none => dispatch helpers p
  | some e => observeFailure e (dispatch helpers p)

-- An object literal can replace an earlier var of the same name. The
-- replacement owns the method. A later argument using the holder name
-- sees this new identity, even if a previous object contained a getter.
def publishHolder : Site → Action Unit
  | .objectMethod generator name method => do
    let s ← snapshot
    require (!s.lexical.contains name && (lookup name s.routines).isNone)
    let kind := if generator then FunctionKind.generator else .ordinary
    let fn ← allocate (.callable kind (inferredName method))
    let obj ← allocate (.object [(.name method,.data fn true)])
    writeGlobal name obj
  | _ => pure ()

def entryState (p : Program) : State :=
  match p.site with
  | .objectMethod .. => {}
  | _ => { reserved := p.reserved }

def run (helpers : Bool) (p : Program) : Action Unit := do
  commands initial p.setup
  publishHolder p.site
  attempt helpers p
  leaveScope
  commands (test helpers) p.after

def Program.check (p : Program) (helpers : Bool) : Bool :=
  match (run helpers p).run (entryState p) with
  | some (.ok (), _) => true
  | _ => false

end JsProof.Test262.Destructuring
