import Test262ForInScopeCapture

/-!
One input in the for-in directory actually uses for-of. Build
the array, pull all three values, and append each digit after reading
the fresh const binding. Only the three one-digit Number values
appearing in this grammar are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open ForOf.Lexical (Atom Site Place Probe Answer State Memory Closure collect globals temporary
  evaluate enter initializePattern statement shared lexical perform prepare)

def spelling (x : Atom) : Option Text :=
  if x = ForOf.Lexical.num 1 then some [49] else
  if x = ForOf.Lexical.num 2 then some [50] else
  if x = ForOf.Lexical.num 3 then some [51] else none

def appendDigit (h : Memory) (out : Text) (v : Atom) : Option (Memory × Text) := do
  let fresh := h.fresh [] true
  let t := h.bind true v
  let .normal x ← ForOf.Lexical.load t fresh | none
  pure (t,out ++ (← spelling x))

def values : Objects.Arrays.Slots :=
  [some (ForOf.Lexical.num 1),some (ForOf.Lexical.num 2),some (ForOf.Lexical.num 3)]

def stringLoop : Option (Memory × Text) := do
  let a ← Objects.Arrays.literal (some 1) values
  let (.value x,_) ← ForOf.Sparse.step .direct a 0 | none
  let (h,s) ← appendDigit {outside := .tdz} [] x
  let (.value y,_) ← ForOf.Sparse.step .direct a 1 | none
  let (h,s) ← appendDigit h s y
  let (.value z,_) ← ForOf.Sparse.step .direct a 2 | none
  let (h,s) ← appendDigit h s z
  let (.done,_) ← ForOf.Sparse.step .direct a 3 | none
  pure (h,s)

theorem retained_digits :
    stringLoop = some (⟨.tdz,[⟨ForOf.Lexical.num 1,true⟩,⟨ForOf.Lexical.num 2,true⟩,
      ⟨ForOf.Lexical.num 3,true⟩]⟩,ascii "123") := rfl

def digits : Option (List Answer) := do
  let (_,s) ← stringLoop
  pure [.normal (text s)]

theorem digit_answer : digits = some [.normal (str "123")] := rfl

end JsProof.Test262.ForInScope
