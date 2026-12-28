import Test262LexicalInitAfter

/-!
The same TDZ rule covers self-initialization, a preceding statement and a callback invoking a captured function. The callback is executed exactly once and a genuine abrupt completion must reach assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open GeneratorMeta (unpack repack)
open ForOf.Lexical (Atom)

inductive SiteKind where
  | script
  | block
  | procedure
  deriving Lean.ToExpr, DecidableEq

inductive Use where
  | prior
  | initializer
  | closure (body : Body)
  deriving Lean.ToExpr, DecidableEq

structure Program where
  whereAt : SiteKind
  fixed : Bool
  use : Use
  deriving Lean.ToExpr

/-- Only the captured cases place the assertion outside the failing scope. -/
def Program.captures (p : Program) := match p.use with
  | .closure _ => true
  | _ => false

def Program.allowed (p : Program) : Bool := p.captures || decide (p.whereAt ≠ .script)

/-- The runtime location is supplied by the scope allocator. Direct cases
execute inside a fresh block or the lexical frame of an invoked function.
The callback with f() instead resolves the binding captured by f. -/
def env (p : Program) (i : Site) (outer : Chain) := bind i p.fixed outer

def declareAfter (i : Site) (v : Atom) (s : Store) : Option Outcome := do
  pure (.ok .undef,← install i v s)

/-- Propagate a failed first statement, or initialize from the right-hand
side once it has evaluated to a normal value. -/
def finishDirect (i : Site) (explicitValue : Option Atom) (out : Outcome) : Option Outcome :=
  match out.1 with
  | .error _ => some out
  | .ok v => declareAfter i (explicitValue.getD v) out.2

def attempt (p : Program) (strict : Bool) (i : Site) (old : Chain)
    (s : Store) : Option Outcome :=
  let localEnv := env p i old
  let fresh := reserve i p.fixed s
  match p.use with
  | .prior =>
    evaluate strict localEnv .identifier fresh >>= finishDirect i (some (initialValue p.fixed))
  | .initializer =>
    evaluate strict localEnv .plus fresh >>= finishDirect i none
  | .closure body =>
    Closure.call ⟨localEnv,strict,body⟩ fresh

theorem attempted (p : Program) (strict : Bool) (i : Site) (old : Chain) (s : Store) :
    attempt p strict i old s = some (.error (.temporal i),reserve i p.fixed s) := by
  have hit : AsyncNamedScope.get (env p i old) = some i := rfl
  have tdz := reserved i p.fixed s
  unfold attempt
  dsimp only
  cases p.use with
  | prior => exact repack (before hit tdz strict .identifier) rfl
  | initializer => exact repack (before hit tdz strict .plus) rfl
  | closure body => exact captured (f := ⟨env p i old,strict,body⟩) hit tdz

inductive ErrorKind where
  | reference
  | typeError
  deriving DecidableEq

def Fault.kind : Fault → ErrorKind
  | .unresolvable | .temporal _ => .reference
  | .immutable _ => .typeError

/-- Project assert.throws to one callback invocation against the fresh
realm's intrinsic constructor. A normal return cannot satisfy the helper. -/
def throws (wanted : ErrorKind) (action : Option Outcome) : Option (Fault × Store) := do
  let (.error fault,t) ← action | none
  guard (fault.kind = wanted)
  pure (fault,t)

theorem throws_iff {wanted action fault t} :
    throws wanted action = some (fault,t) ↔
      action = some (.error fault,t) ∧ fault.kind = wanted := by
  constructor
  · intro h
    obtain ⟨⟨e,s⟩,act,eq⟩ := unpack h
    cases e with
    | ok => cases eq
    | error err =>
      obtain ⟨_,good,eq⟩ := unpack eq
      cases eq
      unfold guard at good
      split at good
      · exact ⟨act,by assumption⟩
      · cases good
  · rintro ⟨rfl,rfl⟩
    dsimp only [throws,Bind.bind,Option.bind,guard]
    rw [ite_eq_left rfl]
    rfl

end JsProof.Test262.LexicalInit
