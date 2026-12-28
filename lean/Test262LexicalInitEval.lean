import Test262LexicalInitAccess
import Test262CompoundNumbers

/-!
The right operand of addition and the store update are reachable only after a successful access. Captured environments keep an address and always use the store present at call time. A successful setter has no explicit return statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open ForOf.Lexical (Atom num)
open Values (Number)

inductive Expression where
  | identifier
  | plus
  | assign
  deriving Lean.ToExpr

def Expression.op : Expression → Access
  | .identifier | .plus => .read
  | .assign => .write (num 1)

/-- Only undefined or Number can reach addition in the admitted closures. -/
def plusOne (v : Atom) : Option Atom := do
  let n ← match v with
    | .primitive .undef => some Number.nan
    | .primitive (.number x) => some x
    | _ => none
  let z ← Compound.ArithmeticNumber.sum n (.ofNat 1)
  pure (.primitive (.number z))

def applyValue (op : Expression) (out : Outcome) : Option Outcome := do
  match out.1 with
  | .error _ => pure out
  | .ok v =>
    match op with
    | .identifier | .assign => pure out
    | .plus => pure (.ok (← plusOne v),out.2)

def evaluate (strict : Bool) (env : Chain) (op : Expression) (s : Store) :=
  access strict env op.op s >>= applyValue op

theorem before {i fixed s env} (hit : AsyncNamedScope.get env = some i)
    (uninit : lookup i s = some ⟨fixed,.tdz⟩) (strict : Bool) (e : Expression) :
    evaluate strict env e s = some (.error (.temporal i),s) := by
  rw [evaluate,temporal hit uninit];rfl

theorem after_read {i fixed s env v} (hit : AsyncNamedScope.get env = some i)
    (ok : lookup i s = some ⟨fixed,.initialized v⟩) (strict : Bool) :
    evaluate strict env .identifier s = some (.ok v,s) := by
  rw [evaluate,Expression.op,ready hit ok];rfl

inductive Body where
  | getter
  | setter
  deriving Lean.ToExpr, DecidableEq

def Body.code : Body → Expression
  | .getter => .plus
  | .setter => .assign

structure Closure where
  captured : Chain
  strict : Bool
  body : Body

def Closure.call (f : Closure) (s : Store) : Option Outcome := do
  let (exit,t) ← evaluate f.strict (none :: f.captured) f.body.code s
  match exit,f.body with
  | .ok _,.setter => pure (.ok .undef,t)
  | _,_ => pure (exit,t)

theorem captured {i fixed s f} (hit : AsyncNamedScope.get (Closure.captured f) = some i)
    (uninit : lookup i s = some ⟨fixed,.tdz⟩) :
    Closure.call f s = some (.error (.temporal i),s) := by
  rw [Closure.call,before (env := none :: f.captured) hit uninit]
  rfl

theorem reading {i fixed s env v w} (hit : AsyncNamedScope.get env = some i)
    (ok : lookup i s = some ⟨fixed,.initialized v⟩) (sum : plusOne v = some w) (strict : Bool) :
    Closure.call ⟨env,strict,.getter⟩ s = some (.ok w,s) := by
  unfold Closure.call
  dsimp only [Body.code,evaluate,Expression.op]
  rw [ready (env := none :: env) hit ok]
  have applied : applyValue .plus (.ok v,s) = some (.ok w,s) := by
    unfold applyValue
    dsimp only
    rw [sum];rfl
  exact GeneratorMeta.repack applied rfl

theorem writing {i s env v} (hit : AsyncNamedScope.get env = some i)
    (ok : lookup i s = some ⟨false,.initialized v⟩) (strict : Bool) :
    Closure.call ⟨env,strict,.setter⟩ s =
      some (.ok .undef,initialized i false (num 1) s) := by
  unfold Closure.call
  dsimp only [Body.code,evaluate,Expression.op]
  rw [set_let (env := none :: env) hit ok]
  rfl

theorem writing_const {i s env v} (hit : AsyncNamedScope.get env = some i)
    (ok : lookup i s = some ⟨true,.initialized v⟩) (strict : Bool) :
    Closure.call ⟨env,strict,.setter⟩ s = some (.error (.immutable i),s) := by
  unfold Closure.call
  dsimp only [Body.code,evaluate,Expression.op]
  rw [set_const (env := none :: env) hit ok]
  rfl

end JsProof.Test262.LexicalInit
