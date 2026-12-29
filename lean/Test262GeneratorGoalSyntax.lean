import Test262GeneratorMetaDynamic

/-!
ECMA-262 (2025) §20.2.1.1.1. Dynamic function arguments
are already Strings. Keep formal parameters and function body
separate. Only the narrow set of fully read operands below can
produce a syntax judgment. Failure to decode has no such meaning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii )

inductive Family where
  | ordinary | async | generator | asyncGenerator
  deriving DecidableEq, Repr, Lean.ToExpr

def Family.star : Family → Bool
  | .generator | .asyncGenerator => true
  | _ => false

def Family.localName : Family → String
  | .ordinary => "Function"
  | .async => "AsyncFunction"
  | .generator => "Generator"
  | .asyncGenerator => "AsyncGenerator"

inductive Phrase where
  | empty | importMeta | suspend
  deriving DecidableEq, Repr, Lean.ToExpr

structure Part where
  name : Option String
  atom : Phrase
  deriving DecidableEq, Repr, Lean.ToExpr

structure Source where
  formals : Part
  body : Part
  deriving DecidableEq, Repr, Lean.ToExpr

namespace Inner
open GeneratorMeta (Tokens)
open GeneratorMeta.Read (take)
open GeneratorMeta.Dynamic (tokenize partition)

def right (family : Family) (ts : Tokens) : Option Phrase := do
  if let some [] := take [.word "import",.dot,.word "meta"] ts then
    return .importMeta
  guard family.star
  let [] ← take [.word "yield"] ts | none
  return .suspend

def simple (x : String) := x == "a" || x == "x"

/-- Each admitted nonempty formal is exactly one identifier with
a default. The statement may also be a standalone expression ending
at the closing brace by automatic semicolon insertion. -/
def fragment (family : Family) (formal : Bool) : Tokens → Option Part
  | [] => some ⟨none,.empty⟩
  | ⟨.word x,_⟩::⟨.eq,_⟩::ts => do
    guard (simple x)
    return ⟨some x,← right family ts⟩
  | ts => do
    guard (!formal)
    return ⟨none,← right family ts⟩

def wrap (s : Text) := 10 :: (s ++ [10])

def parse (k : Family) (args : List Text) : Option Source := do
  let (p,b) := partition args
  let ps ← fragment k true (← tokenize p)
  let body ← fragment k false (← tokenize (wrap b))
  return ⟨ps,body⟩

def Parsed (k : Family) (args : List Text) (s : Source) :=
  ∃ ps bs, tokenize (partition args).1 = some ps ∧
    fragment k true ps = some s.formals ∧
    tokenize (wrap (partition args).2) = some bs ∧
    fragment k false bs = some s.body

theorem parse_iff {k args s} : parse k args = some s ↔ Parsed k args s := by
  unfold parse
  constructor
  · intro h
    obtain ⟨_,a,h⟩ := unpack h
    obtain ⟨_,b,h⟩ := unpack h
    obtain ⟨_,c,h⟩ := unpack h
    obtain ⟨_,d,h⟩ := unpack h
    cases h
    exact ⟨_,_,a,b,c,d⟩
  · rintro ⟨_,_,a,b,c,d⟩
    exact repack a (repack b (repack c (repack d rfl)))
end Inner

end JsProof.Test262.GeneratorGoal
