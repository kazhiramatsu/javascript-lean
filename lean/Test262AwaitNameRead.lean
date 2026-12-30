import Test262BindingLex
import TestNegativeNames
import Test262Source

/-!
Only Script syntax at the top level. Preserve line terminators after async and return, distinguish literal and escaped binding and reference names, and refuse additional declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitName
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open Negative.Names (readName Permitted Role)
open Destructuring.Read (take)

/-- The synthetic marker cannot be emitted by the base word scanner, and escaped keywords are never recognized as keywords. -/
def extra (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) := do
  if idStart c || c == '\\' then
    let (s,t) ← readName c cs
    if s.escaped then
      guard (s.text = "await")
      return (.symbol (.word "#await"),t.rest)
    return (.symbol (.word s.text),t.rest)
  Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part, more) ← extra line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lex (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported await identifier token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line body ts} (h : scan fuel line body = some ts) :
    Scanned line body ts := by
  induction fuel generalizing line body ts with
  | zero =>
    cases body with
    | nil => cases h; exact .done
    | cons => cases h
  | succ fuel ih =>
    cases body with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : extra line c cs with
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨part, more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan, step, next] at h
        | some rest =>
          simp [scan, step, next] at h
          subst ts
          exact .cons step (ih next)

theorem scanned (ok : lex b = .ok ts) : Scanned false (bytes b) ts := by
  unfold lex at ok
  dsimp only at ok
  cases step : scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact scan_sound step


def Allows (strict isModule awaitParam : Bool) (role : Role) (escaped : Bool) :=
  Permitted (strict || isModule) ⟨role,⟨"await",escaped⟩⟩ ∧
  isModule = false ∧ awaitParam = false

theorem allows_iff (s m a : Bool) (r : Role) (e : Bool) :
    Allows s m a r e ↔ m = false ∧ a = false :=
  ⟨fun h => h.2,fun ok => ⟨⟨rfl,fun _ => rfl,fun _ _ => rfl⟩,ok⟩⟩

theorem spelling (s m a : Bool) (r : Role) (e f : Bool) :
    Allows s m a r e ↔ Allows s m a r f :=
  (allows_iff s m a r e).trans (allows_iff s m a r f).symm

inductive Form where
  | asyncDecl (body : Nat)
  | variable (value expected : Nat)
  | classExpr
  | classDecl
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  form : Form
  escaped : Bool
  refEscaped : Option Bool := none
  deriving Repr, DecidableEq, Lean.ToExpr

def name : Destructuring.Reader Bool
  | ⟨.word "await",_⟩::ts => some (false,ts)
  | ⟨.word "#await",_⟩::ts => some (true,ts)
  | _ => none

def small : Destructuring.Reader Nat
  | ⟨.number n,_⟩::ts => do guard (n ≤ 999999); return (n,ts)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  if let some (⟨.word "function",false⟩::t) := take [.word "async"] ts then
    let (e,t) ← name t
    let ⟨.number n,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
    guard (n ≤ 999999)
    let (f,t) ← name (← take [.rc,.word "assert",.lp] t)
    let [] ← take [.word "instanceof",.word "Function",.rp,.semi] t | none
    return ⟨.asyncDecl n,e,some f⟩
  if let some t := take [.word "var",.word "C",.eq,.word "class"] ts then
    let (e,t) ← name t
    let [] ← take [.lc,.rc,.semi] t | none
    return ⟨.classExpr,e,none⟩
  if let some t := take [.word "class"] ts then
    let (e,t) ← name t
    let [] ← take [.lc,.rc] t | none
    return ⟨.classDecl,e,none⟩
  let (e,t) ← name (← take [.word "var"] ts)
  let (n,t) ← small (← take [.eq] t)
  let (f,t) ← name (← take [.semi,.word "assert",.dot,.word "sameValue",.lp] t)
  let (k,t) ← small (← take [.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨.variable n k,e,some f⟩

end JsProof.Test262.AwaitName
