import Test262ModuleGlobalSyntax

/-!
A module's lexical environment and the realm's own data properties are
distinct stores. Callback invocation updates the address captured by
the defining module, even when called through another module's helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open ModuleLive

-- Object conversion of primitive receivers lies outside this fragment.
-- The only dynamic body is an ordinary function returning its receiver.
def bareCall (strict : Bool) : V :=
  if strict then undef else .globalObject

def compileThis (permitted : Bool) : Option V :=
  if permitted then some (bareCall false) else none

structure Host where
  strings : Bool
  saved : V
  deriving DecidableEq, Repr

-- The harness runs before any of the Source Text Modules are linked.
def install (permitted : Bool) : Option Host := do
  let global ← compileThis permitted
  return ⟨permitted,global⟩

def acquire (h : Host) : Source → Option V
  | .helper => some h.saved
  | .functionCall | .functionNew => compileThis h.strings

def standard : Host := ⟨true,.globalObject⟩

theorem strict_bare : bareCall true = undef := rfl

theorem blocked : install false = none := rfl

theorem supplied : install true = some standard := rfl

theorem same_object (via : Source) : acquire standard via = some .globalObject := by
  cases via <;> rfl

inductive Property where
  | data (d : Datum)
  | update (site : Location) (d : Datum)
  deriving DecidableEq, Repr

abbrev Properties := List (String × Property)

def find (key : String) : Properties → Option Property
  | [] => none
  | (x,p)::ps => if key = x then some p else find key ps

-- An absent own property also has no inherited value on admitted names.
-- Its Get result is undefined. A present d = undefined is a separate case.
def readData (key : String) (props : Properties) : Option Datum :=
  match find key props with
  | none => some .undef
  | some (.data d) => some d
  | some (.update ..) => none

def observe (ps : Properties) (key : String) : Check → Option Bool
  | .absent => some (find key ps).isNone
  | .same d => do return Harness.same (← readData key ps) d
  | .strict d => do return Harness.strict (← readData key ps) d
  | .falsy => do return !(← readData key ps).truth

def assign (ps : Properties) (owner key : String) : Payload → Option Properties
  | .literal d => some ((key,.data d)::ps)
  | .callback x d => some ((key,.update ⟨owner,x⟩ d)::ps)
  | .append tail => do
    let .text before ← readData key ps | none
    guard (before.length + tail.length ≤ 9007199254740991)
    return (key,.data (.text (before ++ tail))) :: ps

structure World where
  locals : Env
  props : Properties
  helpers : Nat
  deriving DecidableEq, Repr

def count : Source → Nat
  | .helper => 1
  | _ => 0

def access (host : Host) (owner : String) (s : World) : Receiver → Option World
  | .direct via => do
    let .globalObject ← acquire host via | none
    return { s with helpers := s.helpers + count via }
  | .alias x => do
    let .value .globalObject ← get s.locals ⟨owner,x⟩ | none
    return s

def invoke (s : World) (key : String) : Option World := do
  let some (.update binding d) := find key s.props | none
  let locals ← normal (setValue s.locals binding (.scalar d))
  return {s with locals}

def step (host : Host) (db : Modules.Table) (owner : String) (s : World) : Action → Option World
  | .core c => do
    let locals ← ModuleLive.step db owner s.locals c
    return {s with locals}
  | .capture x via => do
    let .globalObject ← acquire host via | none
    let locals ← normal (setValue s.locals ⟨owner,x⟩ .globalObject)
    return {s with locals,helpers := s.helpers + count via}
  | .write base key payload => do
    let next ← access host owner s base
    guard (fresh key)
    let props ← assign next.props owner key payload
    return {next with props}
  | .test base key how => do
    let next ← access host owner s base
    guard (allowedCheck key how)
    guard (← observe next.props key how)
    return next
  | .call base key => do
    let next ← access host owner s base
    guard (fresh key)
    invoke next key

end JsProof.Test262.ModuleGlobal
