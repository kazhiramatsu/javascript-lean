import Test262RuntimeLex
import Test262LiteralSpaceCoverage
import Test262Source

/-!
ECMA-262 §§11.2.1, 12.2–4, 12.9.4. Each emitted token keeps a separate
raw spelling bit. In particular, a decoded value equal to use strict may
originate from escapes or line continuations and fail the raw test.
The shared runtime scanner owns quotes and comments. Non-ASCII gaps
reuse the scalar table and the same line boundary flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteLex
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Input Lexeme)
open JsProof.Objects.Assign (bind_some_iff)

structure Token where
  atom : Lexeme
  line : Bool
  direct : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

def takeBytes : Input → Input → Option Input
  | [],rest => some rest
  | x::xs,y::ys => if x = y then takeBytes xs ys else none
  | _::_,[] => none

theorem takeBytes_iff : takeBytes key cs = some rest ↔ cs = key ++ rest := by
  induction key generalizing cs with
  | nil =>
    constructor
    · intro ok; cases ok;rfl
    · intro ok;rw [ok];rfl
  | cons x xs ih =>
    cases cs with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      rw [takeBytes]
      by_cases eq : x = y
      · cases eq
        rw [ite_eq_left rfl,ih]
        constructor
        · intro ok;rw [ok];rfl
        · intro ok;cases ok;rfl
      · rw [ite_eq_right eq]
        constructor
        · intro h;cases h
        · intro h;cases h; exact (eq rfl).elim

def exactSpelling (q : Char) (cs : Input) : Bool :=
  decide (q = '\'' ∨ q = '"') &&
    (takeBytes (bytes "use strict" ++ [q]) cs).isSome

theorem spelling_iff : exactSpelling q cs = true ↔
    (q = '\'' ∨ q = '"') ∧ ∃ rest, cs = (bytes "use strict" ++ [q]) ++ rest := by
  rw [exactSpelling,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨choice,seen⟩
    cases read : takeBytes (bytes "use strict" ++ [q]) cs with
    | none => rw [read] at seen;cases seen
    | some rest => exact ⟨choice,rest,takeBytes_iff.mp read⟩
  · rintro ⟨choice,rest,ok⟩
    exact ⟨choice,by rw [takeBytes_iff.mpr ok]; rfl⟩

def different := Lexeme.word "operator:!=="

def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) := do
  if 128 ≤ c.toNat then
    let (n,tail) ← LiteralSpace.step (c::cs)
    return (.space (line || LiteralSpace.isLine n),tail)
  match c,cs with
  | '!', '='::'='::tail => return (.symbol different,tail)
  | _,_ => Runtime.Lex.read false line c cs

def emit (line : Bool) (c : Char) (cs : Input) : Runtime.Lex.Part → Tokens → Tokens
  | .space _,ts => ts
  | .symbol s,ts => ⟨s,line,exactSpelling c cs⟩ :: ts

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,t) ← part line c cs
    return emit line c cs p (← scan fuel p.after t)

inductive Scanned : Bool → Input → Tokens → Prop
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} : part line c cs = some (p,tail) →
      Scanned p.after tail ts → Scanned line (c::cs) (emit line c cs p ts)

theorem sound {fuel} (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ f ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,step,ok⟩ := bind_some_iff.mp ok
      obtain ⟨rest,tail,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .next step (ih tail)

theorem Scanned.deterministic (a : Scanned line cs ts) (b : Scanned line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b;rfl
  | next step _ ih =>
    cases b with
    | next other tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans other))
      rw [ih tail]

def tokenize (cs : Input) := scan (cs.length+1) false cs

def lex (s : String) : JsProof.Result Tokens :=
  match tokenize (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "white-lex" "unsupported script token"

theorem scanned {text ts} (ok : lex text = .ok ts) : Scanned false (bytes text) ts := by
  unfold lex at ok
  cases run : tokenize (bytes text) with
  | none => rw [run] at ok; cases ok
  | some _ => rw [run] at ok; cases ok; exact sound run

def bmp (n : Nat) := decide (n < 0xd800 ∨ 0xdfff < n ∧ n < 65536)

/-- Cooked source for direct eval and the Function constructor is UTF-16.
Only BMP scalars enter the byte scanner. No surrogate replacement is implicit. -/
def fromText (s : Text) : Option Tokens :=
  if s.all bmp then tokenize (s.flatMap LiteralSpace.utf8) else none

theorem nested (ok : fromText s = some ts) :
    s.all bmp = true ∧ Scanned false (s.flatMap LiteralSpace.utf8) ts := by
  unfold fromText at ok
  split at ok
  next yes => exact ⟨yes,sound ok⟩
  next => cases ok

def take : List Lexeme → Tokens → Option Tokens
  | [],rest => some rest
  | x::xs,t::ts => if x = t.atom then take xs ts else none
  | _,_ => none

def string : Tokens → Option (Text × Tokens)
  | ⟨.str s,_,_⟩::t => some (s,t)
  | _ => none

end JsProof.Test262.WhiteLex
