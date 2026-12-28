import Test262RegExpNameMatchCall
import Test262RegExpLegacyPattern

/-! B.1.2.9. A lookalike reference is a sequence of ordinary atoms
on the first non-Unicode pass. A syntactic named group forces a
second pass with named references enabled throughout. Restrict this
extra grammar to one named capture and a sequence of plain atoms and
escapes inside and after it. The anonymous branch keeps the full
numbered-reference analysis of RegExpLegacy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpLegacyNames
open Objects
open Values (Text)
open RegExpSyntax (Reader Chars)
open Objects.RegExpContext (Term)
open RegExpContext.Syntax (join)
open RegExpReferenceNames (Single)

def label (cs : Chars) : Option (Text × Chars) := do
  let name := (cs.takeWhile (· != '>')).map Char.toNat
  let '>' :: tail := cs.dropWhile (· != '>') | none
  guard (RegExpLabel.label name)
  return (name,tail)

def escape (named : Bool) (key : Text) : Reader Term
  | 'k' :: '<' :: cs => do
    if named then
      let (ref,tail) ← label cs
      return (← RegExpReferenceNames.read ref [some key],tail)
    else
      RegExpLegacy.escape 1 false ('k' :: '<' :: cs)
  | 'b' :: _ | 'B' :: _ => none
  | cs => RegExpLegacy.escape 1 named cs

theorem first_pass (name : Text) (cs : Chars) :
    escape false name ('k' :: '<' :: cs) =
      some (RegExpContext.Syntax.literal 107,'<' :: cs) := rfl

theorem resolved (ok : escape true key ('k' :: '<' :: cs) = some (q,tail)) :
    ∃ name i, label cs = some (name,tail) ∧ Single name [some key] i ∧ q = .back i := by
  obtain ⟨⟨name,rest⟩,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,term,last⟩ := Assign.bind_some_iff.mp more
  cases last
  obtain ⟨i,only,rfl⟩ := RegExpReferenceNames.read_iff.mp term
  exact ⟨name,i,found,only,rfl⟩

def atom (named : Bool) (key : Text) : Reader Term
  | [] => none
  | '\\' :: cs => escape named key cs
  | c :: cs => do
    guard (!(bytes "^$.*+?()[]{}|").contains c)
    return (RegExpContext.Syntax.literal c.toNat,cs)

def atoms (named : Bool) (key : Text) : Nat → Term → Reader Term
  | _,q,[] => some (q,[])
  | _,q,')' :: cs => some (q,')' :: cs)
  | n+1,q,cs => do
    let (t,xs) ← atom named key cs
    atoms named key n (join q t) xs
  | 0,_,_ => none

def withName (named : Bool) (key : Text) (cs : Chars) : Option Term := do
  let (body,')' :: tail) ← atoms named key cs.length (.basic .empty) cs | none
  let (whole,[]) ← atoms named key tail.length (.group 1 body) tail | none
  return whole

def namedCode (cs : Chars) : Option RegExpNamedContext.Program := do
  let (key,xs) ← label cs
  let _ ← withName false key xs
  let q ← withName true key xs
  guard (q.upper ≤ 1 ∧ q.slots = [1])
  return ⟨q,[some key],false⟩

theorem two_pass (ok : namedCode cs = some code) :
    ∃ key xs first, label cs = some (key,xs) ∧ withName false key xs = some first ∧
      withName true key xs = some code.body ∧ code.body.upper ≤ 1 ∧ code.body.slots = [1] ∧
      code.names = [some key] ∧ code.unicode = false := by
  obtain ⟨⟨key,xs⟩,name,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,first,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨b,actual,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,safe,last⟩ := Assign.bind_some_iff.mp more
  cases last
  unfold guard at safe
  split at safe
  next bound => exact ⟨key,xs,a,name,first,actual,bound.1,bound.2,rfl,rfl⟩
  next => cases safe

def anonymous (cs : Chars) : Option RegExpNamedContext.Program := do
  let lit ← RegExpLegacy.compile cs
  return ⟨lit.rule.body,List.replicate lit.rule.count none,false⟩

theorem counted (ok : anonymous cs = some code) :
    ∃ first, RegExpLegacy.parseBody 0 cs = some (first,code.names.length,[]) ∧
      RegExpLegacy.parseBody code.names.length cs = some (code.body,code.names.length,[]) ∧
      code.names = List.replicate code.names.length none ∧ code.unicode = false := by
  obtain ⟨lit,body,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  obtain ⟨q,head,parsed,_⟩ := RegExpLegacy.complete body
  dsimp only
  rw [List.length_replicate]
  exact ⟨q,head,parsed,rfl,rfl⟩

def compile (s f : Text) : Option RegExpNamedContext.Program := do
  guard (f.isEmpty && !s.isEmpty && s.length ≤ 160 &&
    s.all fun c => 32 ≤ c && c < 127 && c != 47)
  match s.map Char.ofNat with
  | '(' :: '?' :: '<' :: cs => namedCode cs
  | cs => anonymous cs

def layout (s f : Text) := (compile s f).map RegExpNamedContext.Program.layout

end JsProof.Test262.RegExpLegacyNames
