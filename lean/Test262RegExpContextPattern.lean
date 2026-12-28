import Test262RegExpContextSyntax

/-! Forward assertions, bounded numeric references and local
modifiers in an ASCII pattern. The subject is still UTF-16. Only
non-Unicode execution is admitted. The declared group count bounds
all backreferences before any match attempt. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpContext
open Objects.RegExpContext (Term Rule)
open RegExpSyntax (Chars)
open Syntax (group atom join quantify modes flags)

def expression : Nat → Term → Nat → Chars → Option (Term × Nat × Chars)
  | _,p,n,[] => some (p,n,[])
  | _,p,n,')' :: xs => some (p,n,')' :: xs)
  | k+1,p,n,'|' :: xs => do
    let (q,count,tail) ← expression k (.basic .empty) n xs
    return (.alt p q,count,tail)
  | k+1,p,n,'(' :: xs => do
    let (g,index,xs) ← group n xs
    let (q,count,')' :: tail) ← expression k (.basic .empty) index xs | none
    let (part,rest) ← g.wrap q tail
    expression k (join p part) count rest
  | k+1,p,n,'^' :: xs => expression k (join p (.mark (.line false))) n xs
  | k+1,p,n,'$' :: xs => expression k (join p (.mark (.line true))) n xs
  | k+1,p,n,'\\' :: 'b' :: xs => expression k (join p (.mark (.word true))) n xs
  | k+1,p,n,'\\' :: 'B' :: xs => expression k (join p (.mark (.word false))) n xs
  | k+1,p,n,cs => do
    let (q,xs) ← atom cs
    let (part,rest) ← quantify q xs
    expression k (join p part) n rest
  | _,_,_,_ => none

structure Literal where
  rule : Rule
  flags : Values.Text
  deriving Repr, DecidableEq, Lean.ToExpr

def build (p : Term) (n : Nat) (fs : Chars) : Option Literal :=
  if p.upper ≤ n ∧ n = p.slots.length then
    some ⟨⟨p,n,fs.contains 'g',fs.contains 'y',modes fs⟩,fs.map Char.toNat⟩
  else none

def literal (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: fs := xs.dropWhile (fun c => c != '/') | none
  guard (flags (bytes "giysm") fs && !body.isEmpty && body.length ≤ 512)
  guard (body.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  let (p,n,[]) ← expression body.length (.basic .empty) 0 body | none
  build p n fs

theorem numbered (valid : build p n fs = some r) :
    r.rule.body.upper ≤ r.rule.count ∧ r.rule.count = r.rule.body.slots.length ∧
      r.rule.modes = modes fs ∧ r.flags = fs.map Char.toNat := by
  unfold build at valid
  split at valid
  next good => cases valid;exact ⟨good.1,good.2,rfl,rfl⟩
  next => cases valid

theorem bounded (valid : literal name = some r) :
    r.rule.body.upper ≤ r.rule.count ∧ r.rule.count = r.rule.body.slots.length := by
  unfold literal at valid
  split at valid
  next =>
    dsimp only at valid
    split at valid
    next =>
      obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp valid
      obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp rest
      obtain ⟨⟨p,n,tail⟩,_,done⟩ := Objects.Assign.bind_some_iff.mp rest
      cases tail with
      | nil => exact ⟨(numbered done).1,(numbered done).2.1⟩
      | cons => cases done
    next => cases valid
  next => cases valid

end JsProof.Test262.RegExpContext
