import Test262EqualityEvalRun

/-!
A direct eval site is accepted only for the exact decoded text var x. The intrinsic name, single argument and complete expression are parsed. All other operands are the unshadowed undefined binding, null or void 0.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityEval
open Values (Text)
open GeneratorMeta (V key ascii num str flag unpack repack)
open EvalPreflight (State Body engine Destination)
open EqualityIdentity (Operator)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := StringPair.lex

namespace Read
open AsyncFromSync (take textToken)
open EqualityIdentity.Read (form operator expected diagnostic)

def term : Tokens → Option (Term × Tokens)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::t => some (.discard,t)
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::t => do
    guard (s = source)
    pure (.direct,t)
  | _ => none

theorem exact_text (ok : term (⟨.word "eval",a⟩::⟨.lp,b⟩::⟨.str s,c⟩::⟨.rp,d⟩::ts) =
    some out) : s = source ∧ out = (.direct,ts) := by
  obtain ⟨_,exactSource,last⟩ := unpack ok
  cases last
  exact ⟨allowed exactSource,rfl⟩

def condition (ts : Tokens) : Option (Condition × Tokens) := do
  let (f,t) := form (← take [.word "if",.lp] ts)
  let (left,t) ← term t
  let (op,t) ← operator t
  let (right,t) ← term t
  let (want,t) ← expected f t
  pure (⟨left,op,right,want⟩,← diagnostic t)

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (first,t) ← condition t
    pure (first::(← program fuel t))

end Read

def parse := Read.program 32

end JsProof.Test262.EqualityEval
