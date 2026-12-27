import Test262SymbolRegistryRun

/-! Symbol, Symbol.for and Symbol.keyFor. Conversion precedes lookup
or allocation. A TypeError from another realm cannot satisfy an
assertion expecting the local TypeError constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolRegistryScript
open Symbols
open BigIntMethod (Origin)
open Values (Datum Text)

inductive V where
  | primitive (v : Datum)
  | token (s : Token)
  | wrapped (s : Token)
  | other
  | custom (body : Hook)
  | fn (id : Objects.ObjectId)
  deriving Repr, Lean.ToExpr

def V.typeOf : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .primitive (.flag _) => "boolean"
  | .token _ => "symbol"
  | .fn _ => "function"
  | _ => "object"

def V.text : Option Text → V
  | none => .primitive .undef
  | some t => .primitive (.text t)

inductive Fault where
  | typeError | foreignTypeError | harness
  deriving Repr, Lean.ToExpr, DecidableEq

def typeError : Origin → Fault
  | .current => .typeError
  | .foreign => .foreignTypeError

structure State where
  env : List (String × V) := []
  history : Journal := []
  log : List Entry := []
  assertions : Nat := 0

def State.record (s : State) (o : Observation) : State :=
  {s with log := ⟨s.history,o⟩ :: s.log}

abbrev Output := Except Fault V × State

def allocate (s : State) (e : Event) : Output :=
  (.ok (.token (.allocated (e.cell s.history.length))),{s with history := e :: s.history})

theorem allocates (s : State) (e : Event) :
    (Token.allocated (e.cell s.history.length)).known (allocate s e).2.history = true :=
  issued_iff.mpr (.now rfl)

-- The conversion is partial only at the supported-syntax boundary.
-- Numbers go through the shared checked decimal renderer.
def stringify (r : Origin) : V → Option (Except Fault Text)
  | .primitive .undef => some (.ok (Assignments.ascii "undefined"))
  | .primitive .null => some (.ok (Assignments.ascii "null"))
  | .primitive d => (BigIntWidth.joined (some d)).map .ok
  | .token _ | .wrapped _ => some (.error (typeError r))
  | .custom hook => some (match hook with
    | .text t => .ok t
    | .throwError => .error .harness)
  | _ => none

def invoke (s : State) (r : Origin) (method : Option Method) (x : V) : Option Output := do
  match method,x with
  | some .keyFor,.token t => return (.ok (.text t.key),s.record (.key t t.key))
  | some .keyFor,_ => return (.error (typeError r),s)
  | none,.primitive .undef => return allocate s (.create none)
  | _,_ =>
    match ← stringify r x with
    | .error e => return (.error e,s)
    | .ok text => return allocate s (if method.isSome then .intern text else .create (some text))

theorem key_for_token (r : Origin) (s : State) (t : Token) :
    invoke s r (some .keyFor) (.token t) =
      some (.ok (.text t.key),s.record (.key t t.key)) := rfl

theorem key_for_wrapper (r : Origin) (s : State) (t : Token) :
    invoke s r (some .keyFor) (.wrapped t) = some (.error (typeError r),s) := rfl

theorem no_coercion (r : Origin) (s : State) (hook : Hook) :
    invoke s r (some .keyFor) (.custom hook) = some (.error (typeError r),s) := rfl

theorem throw_before_intern (r : Origin) (s : State) :
    invoke s r (some .intern) (.custom .throwError) = some (.error .harness,s) := rfl

theorem symbol_key_error (r : Origin) (s : State) (t : Token) :
    invoke s r (some .intern) (.token t) = some (.error (typeError r),s) := rfl

theorem canonical (r : Origin) (s : State) (key : Text) :
    invoke s r (some .intern) (.primitive (.text key)) =
      some (allocate s (.intern key)) := rfl

def describe (s : State) : V → Option Output
  | .token t | .wrapped t => some (.ok (.text t.description),s.record (.description t t.description))
  | _ => none

def compare (s : State) : V → V → Option (Bool × State)
  | .token x,.token y =>
    let same := decide (x = y)
    some (same,s.record (.equality x y same))
  | .primitive x,.primitive y => some (Harness.same x y,s)
  | .fn x,.fn y => some (Properties.same (.object x) (.object y),s)
  | .primitive _,_ | _,.primitive _ | .token _,_ | _,.token _ => some (false,s)
  | _,_ => none

end JsProof.Test262.SymbolRegistryScript
