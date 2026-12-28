import Test262RegExpPatternReplaceCells

/-! ECMA-262 (2025) §§9.1.1.4, 13.15 and 16.1.7. Multiple writable
var bindings in the separate Script global projection. Reads of a
missing cell or a cell without a string value leave this fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Text)
open PrimitiveHome (key)
open RegExpSweep (Read Written text Bound)
open TopLevel (Env globalWrite)

theorem either_read (e : Env) (k : Key) (strict : Bool) :
    e.read (.script strict) k = e.read (.script false) k := by
  unfold Env.read
  cases TopLevel.find k e.locals with
  | some => rfl
  | none =>
    cases e.target.own k with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data v w a c => cases w <;> cases a <;> cases c <;> rfl

theorem either_write (e : Env) (k : Key) (v : Objects.Value) (strict : Bool) :
    e.assign (.script strict) k v = e.assign (.script false) k v := by
  unfold Env.assign
  cases TopLevel.find k e.locals with
  | some cell =>
    obtain ⟨old,w⟩ := cell
    cases old <;> cases w <;> rfl
  | none =>
    cases e.target.own k with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data val w a c => cases w <;> cases a <;> cases c <;> rfl

def getText (e : Env) (name : String) : Option Text := do
  let .primitive (.text s) ← e.read (.script false) (key name) | none
  return s

theorem read_text (ok : getText e name = some s) : Read e (key name) (text s) := by
  obtain ⟨v,read,last⟩ := Assign.bind_some_iff.mp ok
  split at last
  next =>
    cases last
    intro strict
    rw [either_read];exact read
  next => cases last

def put (e : Env) (name : String) (v : Objects.Value) : Option Env :=
  e.assign (.script false) (key name) v

theorem assigned (ok : put e name v = some t) : Written e (key name) v t :=
  fun strict => (either_write _ _ _ strict).trans ok

inductive Expr where
  | literal (s : Text)
  | name (id : String)
  deriving Lean.ToExpr

def Expr.eval (e : Env) : Expr → Option Text
  | .literal s => some s
  | .name id => getText e id

inductive ReadExpr (e : Env) : Expr → Text → Prop where
  | literal : ReadExpr e (.literal s) s
  | name : Read e (key x) (text s) → ReadExpr e (.name x) s

theorem read_expr (ok : Expr.eval e a = some s) : ReadExpr e a s := by
  cases a with
  | literal => cases ok;exact .literal
  | name => exact .name (read_text ok)

end JsProof.Test262.RegExpSequence
