import Test262ExpressionEvalGroup
import Test262ScopeEvalInner

/-!
Direct eval receives exactly one text argument, assembled at runtime. No identifier is admitted except the caller's x, which must be a Number if the expression reads it. The generated text is re-tokenized after concatenation and must be a complete expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ExpressionEval
open Values (Number Text)
open GeneratorMeta (unpack repack)

inductive Input where
  | number (n : Nat)
  | text (s : Text)
  deriving Lean.ToExpr

def Input.numeric : Input → Option Number
  | .number n => some (.ofNat n)
  | .text _ => none

def Input.value : Input → Objects.Value
  | .number n => GeneratorMeta.num n
  | .text s => .primitive (.text s)

inductive Argument where
  | literal (s : Text)
  | variableX
  | concat (first last : Text)
  deriving Lean.ToExpr

def source : Input → Argument → Option Text
  | _,.literal s => some s
  | .text s,.variableX => some s
  | .text s,.concat a b => some (a ++ s ++ b)
  | _,_ => none

def decode (s : Text) : Option Expr := do
  guard (s.all (fun x => x < 128 && x != 47))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  let ts ← scan (s.length+1) false (ScopeEval.Inner.code s)
  let (e,[]) ← expression ts | none
  pure e

def Parsed (s : Text) (e : Expr) : Prop :=
  s.all (fun x => x < 128 && x != 47) = true ∧
  (ScopeEval.Inner.code s).map Char.toNat = s ∧
  ∃ ts, scan (s.length+1) false (ScopeEval.Inner.code s) = some ts ∧
    expression ts = some (e,[])

theorem parsed_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro ok
    obtain ⟨_,plain,ok⟩ := unpack ok
    obtain ⟨_,roundtrip,ok⟩ := unpack ok
    obtain ⟨ts,lexed,ok⟩ := unpack ok
    obtain ⟨⟨_,rest⟩,parsed,ok⟩ := unpack ok
    cases rest <;> cases ok
    exact ⟨ScopeEval.allowed plain,ScopeEval.allowed roundtrip,_,lexed,parsed⟩
  · rintro ⟨plain,roundtrip,ts,lexed,parsed⟩
    exact repack (x := ()) (by rw [guard,ite_eq_left plain];rfl)
      (repack (x := ()) (by rw [guard,ite_eq_left roundtrip];rfl)
        (repack lexed (repack parsed rfl)))

def direct (x : Input) (arg : Argument) : Option Prim := do
  let s ← source x arg
  let e ← decode s
  eval x.numeric e

def Executes (x : Input) (arg : Argument) (result : Prim) : Prop :=
  ∃ s e, source x arg = some s ∧ Parsed s e ∧ Evaluates x.numeric e result

theorem direct_iff {x arg result} : direct x arg = some result ↔ Executes x arg result := by
  constructor
  · intro ok
    obtain ⟨s,utf,ok⟩ := unpack ok
    obtain ⟨e,read,ok⟩ := unpack ok
    exact ⟨s,e,utf,parsed_iff.mp read,eval_iff.mp ok⟩
  · rintro ⟨s,e,utf,read,ev⟩
    exact repack utf (repack (parsed_iff.mpr read) (eval_iff.mpr ev))

theorem generated {s a b result} :
    Executes (.text s) (.concat a b) result ↔
    ∃ e, Parsed (a ++ s ++ b) e ∧ ∀ v, Evaluates v e result := by
  constructor
  · rintro ⟨_,e,exactString,read,ev⟩
    cases exactString
    exact ⟨e,read,independent ev⟩
  · rintro ⟨_,read,all⟩
    exact ⟨_,_,rfl,read,all _⟩

end JsProof.Test262.ExpressionEval
