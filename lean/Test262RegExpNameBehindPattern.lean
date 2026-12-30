import ObjectRegExpDirectionNamesRun
import Test262RegExpDirectional

/-! Capture names are recorded before descending into a group. Only
ASCII identifier letters, the listed escapes, dot and alphanumerics
are admitted. Both modes use the same syntax and differ at execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNameBehind
open Objects
open RegExpDirections (Term)
open RegExpDirectionNames (Rule)
open RegExpNames (Names)
open Values (Text Datum)
open RegExpSyntax (Chars Reader)
open RegExpDirectional (Group quantify join)

def recorded (name : Text) (ns : Names) := ns.any (fun n => decide (some name = n))

private theorem seen (member : some name ∈ ns) : recorded name ns = true := by
  induction member with
  | head =>
    rw [recorded,List.any_cons,decide_eq_true rfl]
    rfl
  | tail y _ ih =>
    change (decide (some name = y) || recorded name _) = true
    rw [ih,Bool.or_true]

def reserve (ns : Names) (xs : Chars) : Option (Group × Names × Chars) := do
  let label := (xs.takeWhile Char.isAlpha).map Char.toNat
  let '>' :: more := xs.dropWhile Char.isAlpha | none
  if label ≠ [] ∧ recorded label ns = false then
    some (.capture (ns.length+1),ns ++ [some label],more)
  else none

theorem reserved (ok : reserve ns xs = some (g,updated,more)) :
    ∃ name, name ≠ [] ∧ some name ∉ ns ∧ updated = ns ++ [some name] ∧
      g = Group.capture (ns.length+1) := by
  unfold reserve at ok
  dsimp only at ok
  split at ok
  next =>
    split at ok
    next done =>
      cases ok
      refine ⟨_,done.1,?_,rfl,rfl⟩
      intro mem
      have hit := seen mem
      rw [done.2] at hit
      cases hit
    next => cases ok
  next => cases ok

def group (ns : Names) : Chars → Option (Group × Names × Chars)
  | '?' :: '<' :: '=' :: t => some (.look .backward true,ns,t)
  | '?' :: '<' :: '!' :: t => some (.look .backward false,ns,t)
  | '?' :: '<' :: t => reserve ns t
  | '?' :: '=' :: t => some (.look .forward true,ns,t)
  | '?' :: '!' :: t => some (.look .forward false,ns,t)
  | '?' :: ':' :: t => some (.plain,ns,t)
  | '?' :: _ => none
  | t => some (.capture (ns.length+1),ns ++ [none],t)

def one (a : RegExpUnit.Atom) (invert := false) : Term := .one ⟨[.atom a],invert⟩

def atom : Reader Term
  | '\\' :: 'w' :: t => some (one .wordChar,t)
  | '\\' :: 'W' :: t => some (one .wordChar true,t)
  | '\\' :: 'd' :: t => some (one .digit,t)
  | '\\' :: 'D' :: t => some (one .digit true,t)
  | '.' :: t => some (.dot,t)
  | c :: t => if c.isAlphanum then some (one (.literal c.toNat),t) else none
  | [] => none

def expression : Nat → Term → Names → Chars → Option (Term × Names × Chars)
  | _,p,n,[] => some (p,n,[])
  | _,p,n,')' :: xs => some (p,n,')' :: xs)
  | k+1,p,n,'|' :: xs => do
    let (q,count,tail) ← expression k (.empty) n xs
    return (.alt p q,count,tail)
  | k+1,p,n,'(' :: xs => do
    let (g,index,xs) ← group n xs
    let (q,count,')' :: tail) ← expression k (.empty) index xs | none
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

def build (p : Term) (ns : Names) (fs : Chars) : Option Literal :=
  if p.upper ≤ ns.length ∧ ns.length = p.slots.length ∧ (fs = [] ∨ fs = ['u']) then
    some ⟨⟨p,ns,!fs.isEmpty⟩,fs.map Char.toNat⟩
  else none

def literal (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: fs := xs.dropWhile (fun c => c != '/') | none
  guard (!body.isEmpty && body.length ≤ 512)
  let (p,ns,[]) ← expression body.length .empty [] body | none
  build p ns fs

theorem numbered (ok : build p ns fs = some r) :
    r.rule.body.upper ≤ r.rule.names.length ∧
    r.rule.names.length = r.rule.body.slots.length ∧
    ((r.rule.unicode = false ∧ r.flags = []) ∨ (r.rule.unicode = true ∧ r.flags = [117])) := by
  unfold build at ok
  split at ok
  next yes =>
    cases ok
    refine ⟨yes.1,yes.2.1,?_⟩
    rcases yes.2.2 with rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  next => cases ok

end JsProof.Test262.RegExpNameBehind
