import ObjectRegExpNamedDispatch
import Test262RegExpNameAtoms
import Test262RegExpNameCreate

/-! Start numbering at a left parenthesis, in source order.
This grammar allows noncapturing groups but requires globally unique
names. The matcher and its result layout come from the same parse. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNameGrammar
open Objects
open Values (Text)
open Objects.RegExpContext (Term)
open RegExpNames (Names)
open RegExpReferenceNames (indices NamesAt)

def named (names : Names) (input : Text) : Option (Names × Text) := do
  let (label,rest) ← key input
  if indices label 1 names = [] then return (names ++ [some label],rest)
  none

theorem fresh (ok : named names input = some (target,rest)) :
    ∃ name, key input = some (name,rest) ∧ target = names ++ [some name] ∧
      ∀ i, ¬ NamesAt name 1 names i := by
  obtain ⟨⟨name,tail⟩,label,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next newName =>
    cases more
    refine ⟨name,label,rfl,?_⟩
    intro i seen
    have mem := RegExpReferenceNames.names_iff.mpr seen
    rw [newName] at mem
    cases mem
  next => cases more

def group (names : Names) : Text → Option (Option Nat × Names × Text)
  | 63 :: 58 :: xs => some (none,names,xs)
  | 63 :: 60 :: xs => do
    let (next,rest) ← named names xs
    return (some (names.length+1),next,rest)
  | 63 :: _ => none
  | xs => some (some (names.length+1),names ++ [none],xs)

def wrap (body : Term) : Option Nat → Term
  | none => body
  | some i => .group i body

def expression : Nat → Term → Names → Text → Option (Term × Names × Text)
  | _,p,ns,[] => some (p,ns,[])
  | _,p,ns,41 :: xs => some (p,ns,41 :: xs)
  | k+1,p,ns,124 :: xs => do
    let (q,more,rest) ← expression k (.basic .empty) ns xs
    return (.alt p q,more,rest)
  | k+1,p,ns,40 :: xs => do
    let (slot,more,body) ← group ns xs
    let (q,next,41 :: tail) ← expression k (.basic .empty) more body | none
    let (piece,rest) := quantify (wrap q slot) tail
    expression k (append p piece) next rest
  | k+1,p,ns,c :: xs => do
    let (q,tail) ← atom ns (c :: xs)
    let (piece,rest) := quantify q tail
    expression k (append p piece) ns rest
  | _,_,_,_ => none

def compile (s f : Text) : Option RegExpNamedContext.Program := do
  let mode ← RegExpNamePattern.alphabet f
  let (body,names,[]) ← expression s.length (.basic .empty) [] s | none
  guard (names.length ≤ 128 && RegExpNames.hasNames names && body.upper ≤ names.length)
  return ⟨body,names,mode⟩

def layout (s f : Text) : Option RegExpNames.Program :=
  (compile s f).map RegExpNamedContext.Program.layout

theorem compiled (ok : compile s f = some code) :
    RegExpNamePattern.alphabet f = some code.unicode ∧
    expression s.length (.basic .empty) [] s = some (code.body,code.names,[]) ∧
    code.names.length ≤ 128 ∧ RegExpNames.hasNames code.names = true ∧
    code.body.upper ≤ code.names.length ∧ layout s f = some code.layout := by
  have projected : layout s f = some code.layout := by rw [layout,ok];rfl
  obtain ⟨_,mode,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,ns,tail⟩,parsed,last⟩ := Assign.bind_some_iff.mp rest
  cases tail with
  | cons => cases last
  | nil =>
    dsimp only at last
    obtain ⟨_,admit,done⟩ := Assign.bind_some_iff.mp last
    cases done
    unfold guard at admit
    split at admit
    next yes =>
      obtain ⟨earlier,bounded⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨small,labels⟩ := Bool.and_eq_true_iff.mp earlier
      exact ⟨mode,parsed,of_decide_eq_true small,labels,of_decide_eq_true bounded,projected⟩
    next => cases admit

end JsProof.Test262.RegExpNameGrammar
