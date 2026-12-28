import Test262RegExpDelimiterClass

/-! The common context matcher interprets the resulting term.
The literal reader rechecks the raw delimiter and every flag,
then requires complete Pattern consumption and valid numbering. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpDelimiter
open Objects.RegExpContext (Term)
open Objects.Assign (bind_some_iff)
open RegExpSyntax (Chars)
open RegExpContext (Literal build numbered)
open RegExpContext.Syntax (group join quantify flags)
open RegExpDelimiterScan (splitBody exact_split)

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

def literal (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let (cs,fs) ← splitBody xs
  if flags (bytes "giysm") fs then
    let (q,n,[]) ← expression cs.length (.basic .empty) 0 cs | none
    build q n fs
  else none

structure Decoded (name : String) (p : Literal) : Prop where
  exact : ∃ cs fs, bytes name = '/' :: cs ++ '/' :: fs ∧ flags (bytes "giysm") fs = true ∧
    expression cs.length (.basic .empty) 0 cs = some (p.rule.body,p.rule.count,[]) ∧
    p.flags = fs.map Char.toNat ∧ p.rule.modes = RegExpContext.Syntax.modes fs ∧
    p.rule.global = fs.contains 'g' ∧ p.rule.sticky = fs.contains 'y'
  numbering : p.rule.body.upper ≤ p.rule.count ∧ p.rule.count = p.rule.body.slots.length

theorem decoded (ok : literal name = some p) : Decoded name p := by
  unfold literal at ok
  split at ok
  next seen =>
    obtain ⟨⟨cs,fs⟩,read,rest⟩ := bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next yes =>
      obtain ⟨⟨q,n,xs⟩,term,done⟩ := bind_some_iff.mp rest
      cases xs with
      | cons => cases done
      | nil =>
        change build q n fs = some p at done
        have valid := numbered done
        unfold build at done
        split at done
        next =>
          cases done
          have src := exact_split read
          refine ⟨⟨cs,fs,?_,yes,term,rfl,rfl,rfl,rfl⟩,valid.1,valid.2.1⟩
          rw [seen,src];rfl
        next => cases done
    next => cases rest
  next => cases ok

theorem word_boundary :
    expression 1 (.basic .empty) 0 ['\\','b'] = some (.mark (.word true),0,[]) := rfl

end JsProof.Test262.RegExpDelimiter
