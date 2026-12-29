import Test262MathSumArray
import Test262Lex
import Test262NumberSpellingExponent
import Test262Source

/-!
Each complete assertion closes before the next line feed. Independently lexed empty pieces must consist only of trivia. The scanner checks the full decimal token and each optional unary sign. Every array element and expected value is converted before comparing the exact one-round sum.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

structure Assertion where
  values : List Number
  expected : Number
  deriving Repr, Lean.ToExpr

abbrev Item := Option Assertion
abbrev Program := List Item
abbrev Tokens := List String

def unsigned (s : Bool) : Lex.Tokens → Option (Number × Lex.Tokens)
  | ⟨.decimal n,_,_⟩::t => do return (← NumberSpelling.fromParts s n 0,t)
  | ⟨.fraction c e,_,_⟩::t => do return (← NumberSpelling.fromParts s c e,t)
  | ⟨.word "NaN",_,_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_,_⟩::t => some (NumberSpelling.exceptional s,t)
  | _ => none

def operand : Lex.Tokens → Option (Number × Lex.Tokens)
  | ⟨.sign s,_,_⟩::t => unsigned s t
  | ts => unsigned false ts

def arguments : Nat → Lex.Tokens → Option (List Number × Lex.Tokens)
  | 0,_ => none
  | _+1,⟨.rb,_,_⟩::t => some ([],t)
  | fuel+1,ts => do
    let (x,r) ← operand ts
    match r with
    | ⟨.rb,_,_⟩::t => pure ([x],t)
    | ⟨.comma,_,_⟩::t =>
      let (xs,rest) ← arguments fuel t
      pure (x::xs,rest)
    | _ => none

def assertion : Lex.Tokens → Option Assertion
  | ⟨.word "assert",_,_⟩::⟨.dot,_,_⟩::⟨.word "sameValue",_,_⟩::⟨.lp,_,_⟩::
    ⟨.word "Math",_,_⟩::⟨.dot,_,_⟩::⟨.word "sumPrecise",_,_⟩::⟨.lp,_,_⟩::
    ⟨.lb,_,_⟩::t => do
    let (xs,⟨.rp,_,_⟩::⟨.comma,_,_⟩::rest) ← arguments 65 t | none
    let (v,[⟨.rp,_,_⟩,⟨.semi,_,_⟩]) ← operand rest | none
    pure ⟨xs,v⟩
  | _ => none

def decode (line : String) : Option Item := do
  guard ((bytes line).all (fun c => decide (c.toNat < 128) && decide (c.toNat ≠ 10)))
  if let '/'::'/'::comment := bytes line then
    guard (comment.all (fun c => decide (c.toNat ≠ 13)))
    return none
  let .ok ts := Lex.lexAll line | none
  match ts with
  | [] => pure none
  | _ => pure (some (← assertion ts))

def check : Item → Bool
  | none => true
  | some a => decide (a.values.length ≤ Objects.Arrays.maxLength) && (sum a.values).sameValue a.expected

def Proof : Item → Prop
  | none => True
  | some a => a.values.length ≤ Objects.Arrays.maxLength ∧ Summed a.values a.expected

theorem check_iff : check it = true ↔ Proof it := by
  cases it with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some a =>
    rw [check,Proof,Bool.and_eq_true,decide_eq_true_eq,Number.sameValue_iff,summed_iff]
    exact ⟨fun h => ⟨h.1,Nat.le_trans h.1 (by decide),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

def lines : List Char → String → Option Tokens
  | [],a => some [a]
  | '\n'::cs,a => do return a :: (← lines cs "")
  | c::cs,a => if c.toNat < 128 then lines cs (a.push c) else none

def lex (body : String) : JsProof.Result Tokens :=
  match lines (bytes body) "" with
  | some ts => .ok ts
  | none => reject "math-sum" "unsupported non-ASCII byte"
def parse (ts : Tokens) : Option Program := ts.mapM decode

def has : Program → Bool
  | [] => false
  | none::xs => has xs
  | some _::_ => true

def approved (p : Program) := has p && p.all check

end JsProof.Test262.MathSum
