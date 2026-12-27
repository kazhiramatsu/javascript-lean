import Test262ForOfRead
import Test262AsyncNamedScopeCell
import ObjectModel

/-!
One queried name in a lexically nested chain. The environment
resolves addresses using AsyncNamedScope. Reads dereference a common
store, including the uninitialized loop-head record and retained
per-iteration records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
abbrev Atom := Objects.Value
def num (i : Nat) : Atom := .primitive (.number (.ofNat i))
def undefinedText : Atom := .primitive (.text (GeneratorMeta.ascii "undefined"))

inductive Slot where
  | tdz | initialized (value : Atom)
  deriving DecidableEq, Lean.ToExpr

/-- Addresses, rather than value copies, are captured. The single
head address is fresh for each admitted Script, which has one loop. -/
inductive Address where
  | outer | head | iteration (index : Nat)
  deriving DecidableEq, Lean.ToExpr

abbrev Environment := AsyncNamedScope.Environment Address

def extend (parent : Environment) (a : Address) (immutable : Bool) : Environment :=
  some ⟨a,!immutable,immutable⟩ :: parent

def globals := extend [] .outer false

def temporary (old : Environment) (binds : Bool) :=
  if binds then extend old .head false else none :: old

structure Local where
  value : Atom
  immutable : Bool

structure Memory where
  outside : Slot
  locals : List Local := []

def Memory.outerWrite (h : Memory) (v : Atom) : Memory :=
  { h with outside := .initialized v }

def Memory.bind (h : Memory) (immutable : Bool) (x : Atom) : Memory :=
  { h with locals := h.locals ++ [⟨x,immutable⟩] }

def Memory.fresh (h : Memory) (old : Environment) (immutable : Bool) : Environment :=
  extend old (.iteration h.locals.length) immutable

def findLocal : List Local → Nat → Option Local
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => findLocal xs i

def Memory.lookup (h : Memory) : Address → Option Slot
  | .outer => some h.outside
  | .head => some .tdz
  | .iteration i => (findLocal h.locals i).map fun b => .initialized b.value

inductive Answer where
  | normal (v : Atom)
  | referenceError
  deriving Lean.ToExpr, DecidableEq

def load (h : Memory) (env : Environment) : Option Answer :=
  match AsyncNamedScope.get env with
  | none => some .referenceError
  | some a => do
    let value ← h.lookup a
    match value with
    | .tdz => some .referenceError
    | .initialized x => some (.normal x)

/-- Evaluation of typeof x as a statement inside a function discards
its normal value. An unresolved name is special. A resolved,
uninitialized declarative binding still throws. -/
def typeStatement (h : Memory) (env : Environment) : Option Answer := do
  if (AsyncNamedScope.get env).isNone then some (.normal .undef)
  else
    match ← load h env with
    | .normal _ => some (.normal .undef)
    | .referenceError => some .referenceError

inductive Body where
  | returning | probeType
  deriving DecidableEq, Lean.ToExpr

structure Closure where
  env : Environment
  body : Body := .returning

def Closure.invoke (f : Closure) (h : Memory) :=
  match f.body with
  | .returning => load h (none::f.env)
  | .probeType => typeStatement h (none::f.env)

theorem missing_type (h : Memory) : typeStatement h [] = some (.normal .undef) := rfl

theorem head_tdz (h : Memory) (old : Environment) :
    load h (temporary old true) = some .referenceError ∧
    Closure.invoke ⟨temporary old true,.probeType⟩ h = some .referenceError := ⟨rfl,rfl⟩

theorem head_no_x (h : Memory) (old : Environment) :
    load h (temporary old false) = load h old := rfl

theorem live_outer (h : Memory) (v : Atom) :
    Closure.invoke ⟨globals,.returning⟩ (h.outerWrite v) = some (.normal v) := rfl

end JsProof.Test262.ForOf.Lexical
