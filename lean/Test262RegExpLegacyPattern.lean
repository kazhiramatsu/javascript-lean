import Test262RegExpLegacyClass

/-! Annex B.1.2 grammar for closed ASCII patterns with no Unicode
flags, no named captures and no local flag modifiers. The first pass
finds the number of capturing parentheses. The second uses that number
for decimal references, including references to later groups, and must
produce exactly the same number. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpLegacy
open Objects.RegExpContext (Term)
open RegExpSyntax (Reader Chars)
open RegExpContext (Literal build numbered)
open RegExpContext.Syntax (join quantified)
open Values (Text)

def braces (xs : Chars) : Bool :=
  if xs.head?.any digit then
    match xs.dropWhile digit with
    | '}' :: _ => true
    | ',' :: ys => (ys.dropWhile digit).head? == some '}'
    | _ => false
  else false

def quantify (q : Term) : Reader Term
  | '{' :: xs =>
    if braces xs then RegExpContext.Syntax.quantify q ('{' :: xs) else some (q,'{' :: xs)
  | xs => RegExpContext.Syntax.quantify q xs

theorem quantifier_priority (yes : braces xs = true) (q : Term) :
    quantify q ('{'::xs) = RegExpContext.Syntax.quantify q ('{'::xs) := by
  rw [quantify,yes];rfl

theorem extended_brace (no : braces xs = false) (q : Term) :
    quantify q ('{'::xs) = some (q,'{'::xs) := by rw [quantify,no];rfl

def atom (count : Nat) : Reader Term
  | [] => none
  | '.' :: xs => some (.dot,xs)
  | '\\' :: xs => escape count false xs
  | '[' :: xs => do
    let (cls,tail) ← bracket false xs
    return (.basic (.one cls),tail)
  | c :: xs => do
    guard (!(bytes "^$.*+?([|)").contains c && !(c == '{' && braces xs))
    return (RegExpContext.Syntax.literal c.toNat,xs)

inductive Group where
  | capture (i : Nat)
  | plain
  | ahead (positive : Bool)

def group (i : Nat) : Chars → Option (Group × Nat × Chars)
  | '?' :: '=' :: xs => some (.ahead true,i,xs)
  | '?' :: '!' :: xs => some (.ahead false,i,xs)
  | '?' :: ':' :: xs => some (.plain,i,xs)
  | '?' :: _ => none
  | xs => some (.capture (i+1),i+1,xs)

def Group.wrap (a : Group) (q : Term) : Term :=
  match a with
  | .capture i => .group i q
  | .plain => q
  | .ahead yes => .ahead yes q

theorem quantified_ahead (positive : Bool) (p : Term) (xs : Chars) :
    quantify ((Group.ahead positive).wrap p) ('+' :: xs) =
      some (quantified (.ahead positive p) 1 none xs) := rfl

def expression (total : Nat) : Nat → Term → Nat → Chars → Option (Term × Nat × Chars)
  | _,p,n,[] => some (p,n,[])
  | _,p,n,')' :: xs => some (p,n,')' :: xs)
  | k+1,p,n,'|' :: xs => do
    let (q,count,tail) ← expression total k (.basic .empty) n xs
    return (.alt p q,count,tail)
  | k+1,p,n,'(' :: xs => do
    let (g,index,xs) ← group n xs
    let (q,count,')' :: tail) ← expression total k (.basic .empty) index xs | none
    let (part,rest) ← quantify (g.wrap q) tail
    expression total k (join p part) count rest
  | k+1,p,n,'^' :: xs => expression total k (join p (.mark (.line false))) n xs
  | k+1,p,n,'$' :: xs => expression total k (join p (.mark (.line true))) n xs
  | k+1,p,n,'\\' :: 'b' :: xs => expression total k (join p (.mark (.word true))) n xs
  | k+1,p,n,'\\' :: 'B' :: xs => expression total k (join p (.mark (.word false))) n xs
  | k+1,p,n,cs => do
    let (q,tail) ← atom total cs
    let (part,rest) ← quantify q tail
    expression total k (join p part) n rest
  | _,_,_,_ => none

def parseBody (count : Nat) (cs : Chars) :=
  expression count cs.length (.basic .empty) 0 cs

def compile (cs : Chars) : Option Literal := do
  let (_,n,[]) ← parseBody 0 cs | none
  let (p,k,[]) ← parseBody n cs | none
  if n = k then build p k [] else none

theorem complete (ok : compile cs = some lit) :
    ∃ first, parseBody 0 cs = some (first,lit.rule.count,[]) ∧
      parseBody lit.rule.count cs = some (lit.rule.body,lit.rule.count,[]) ∧
      lit.rule.body.upper ≤ lit.rule.count ∧ lit.rule.count = lit.rule.body.slots.length ∧
      lit.flags = [] := by
  obtain ⟨⟨first,n,r⟩,counted,next⟩ := Objects.Assign.bind_some_iff.mp ok
  cases r with
  | cons => cases next
  | nil =>
    obtain ⟨⟨p,k,r⟩,parsed,done⟩ := Objects.Assign.bind_some_iff.mp next
    cases r with
    | cons => cases done
    | nil =>
      dsimp only at done
      split at done
      next eq =>
        subst k
        have bound := numbered done
        unfold build at done
        split at done
        next => cases done;exact ⟨first,counted,parsed,bound.1,bound.2.1,rfl⟩
        next => cases done
      next => cases done

def literal (spelling : String) : Option Literal := do
  let '/' :: body := bytes spelling | none
  let '/' :: rev := body.reverse | none
  let cs := rev.reverse
  guard (!cs.isEmpty && cs.length ≤ 160 &&
    cs.all fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '/')
  compile cs

end JsProof.Test262.RegExpLegacy
