import Test262WhiteLex

/-!
§§11.2–11.2.1 and 12.10. The first non-string statement ends the
prologue, even if that statement is empty. A quote's line continuation
does not set the next token's line bit. Only raw spelling enters the
mode equation. Unsupported continuations are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Directive
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)

inductive Item where
  | literal (cooked : Text) (direct : Bool)
  | other
  deriving Repr, Lean.ToExpr

abbrev Body := List Item

def localMode : Body → Bool
  | [] | .other::_ => false
  | .literal _ raw :: more => raw || localMode more

def effective (parent : Bool) (code : Body) := parent || localMode code

theorem inherited (code : Body) : effective true code = true := rfl

theorem ignores_suffix (pre post : Body) :
    localMode (pre ++ .other :: post) = localMode pre := by
  induction pre with
  | nil => rfl
  | cons item xs ih =>
    cases item with
    | other => rfl
    | literal =>
      rw [List.cons_append,localMode,localMode,ih]

theorem no_escape (v : Text) (code : Body) (parent : Bool) :
    effective parent (.literal v false :: code) = effective parent code := rfl

theorem exact_directive (v : Text) (code : Body) (parent : Bool) :
    effective parent (.literal v true :: code) = true := by cases parent <;> rfl

inductive Active : Body → Prop where
  | head : Active (.literal v true :: code)
  | next : Active code → Active (.literal v raw :: code)

theorem active_iff : localMode code = true ↔ Active code := by
  induction code with
  | nil =>
    constructor
    · intro h;cases h
    · intro h;cases h
  | cons x xs ih =>
    cases x with
    | other =>
      constructor
      · intro h;cases h
      · intro h;cases h
    | literal v raw =>
      rw [localMode,Bool.or_eq_true,ih]
      constructor
      · rintro (rfl | h)
        · exact .head
        · exact .next h
      · intro h
        cases h with
        | head => exact .inl rfl
        | next yes => exact .inr yes

theorem strict_iff : effective parent code = true ↔ parent = true ∨ Active code := by
  rw [effective,Bool.or_eq_true,active_iff]

/-- These are the only following tokens permitted by the clients after an
unterminated directive. None can continue a string expression. -/
def startsItem : Lexeme → Bool
  | .str _ => true
  | .word w => ["var","return","function","assert","test262unresolvable","eval",
      "public","anotherVariable","data"].any (· == w)
  | _ => false

/-- ASI is also permitted before a closing brace or at end of input. -/
def endLiteral : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_,_⟩::t => some t
  | ⟨.rc,line,mode⟩::t => some (⟨.rc,line,mode⟩::t)
  | tok::t => if tok.line && startsItem tok.atom then some (tok::t) else none

def literals : Nat → Tokens → Option (Body × Tokens)
  | 0,_ => none
  | n+1,⟨.str s,_,mode⟩::t => do
    let tail ← endLiteral t
    let (more,rest) ← literals n tail
    pure (.literal s mode :: more,rest)
  | _+1,ts => some ([],ts)

def isString : Tokens → Bool
  | ⟨.str _,_,_⟩::_ => true
  | _ => false

inductive Prefix : Tokens → Body → Tokens → Prop where
  | endBlock : isString ts = false → Prefix ts [] ts
  | literal : endLiteral t = some tail → Prefix tail code rest →
      Prefix (⟨.str s,line,mode⟩::t) (.literal s mode::code) rest

theorem complete_prefix (ok : literals fuel ts = some (code,rest)) :
    Prefix ts code rest := by
  induction fuel generalizing ts code rest with
  | zero => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact .endBlock rfl
    | cons tok t =>
      obtain ⟨sym,line,mode⟩ := tok
      cases sym <;> try (cases ok;exact .endBlock rfl)
      obtain ⟨tail,done,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨more,r⟩,read,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .literal done (ih read)

theorem Prefix.exhausted (parsed : Prefix ts code rest) :
    isString rest = false ∧ ∀ more, localMode (code ++ .other :: more) = localMode code := by
  refine ⟨?_,ignores_suffix code⟩
  induction parsed with
  | endBlock endWord => exact endWord
  | literal _ _ ih => exact ih

def leading (ts : Tokens) := literals (ts.length+1) ts

def continuation (ts : Tokens) : Option Tokens := do
  let tok :: rest := ts | none
  guard (!tok.line)
  pure (tok::rest)

def textMessage (ts : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] ts then return t
  let (_,t) ← string (← take [.comma] ts)
  take [.rp,.semi] t

end JsProof.Test262.Directive
