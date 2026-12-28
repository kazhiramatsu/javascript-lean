import Test262RegExpTextCollectMap
import Test262RegExpTextCollectConcat
import Test262RegExpTextCollectFrom

/-! The method reference Array.from is evaluated before its argument.
The input and both projections have separate immutable local names.
All three outputs are actual arrays, allocated on the previous heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open RegExpBorrowedText (Header Literal)
open RegExpMatch (resolve Resolved resolved)
open StringScripts (World)
open PrimitiveHome (key)
open TopLevel (Env)

structure Steps where
  input : String
  first : String
  left : Selector
  second : String
  right : Selector
  deriving Lean.ToExpr

def LocalConstant (s : String) (i : ObjectId) :=
  ∀ strict, ∃ a b, (Env.mk {} []).declare (.script strict) (key s) .constant = some a ∧
    a.read (.script strict) (key s) = none ∧
    a.initialize (key s) (.object i) = some b ∧ b.read (.script strict) (key s) = some (.object i)

theorem local_const (s : String) (i : ObjectId) : LocalConstant s i := by
  intro strict
  exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _⟩

def evaluate (f : Header) (p : Steps) (h : World) (r : Literal) :
    Option (ObjectId × World) := do
  let (x,t) ← RegExpBorrowedText.prepare f h r
  if resolve t fromSites then
    let (a,u) ← RegExpTextClone.start x t f.input
    let (i,v) ← collect a u
    let budget := f.subject.length + 2
    let (j,y) ← project p.left budget i v
    let (k,z) ← project p.right budget i y
    concat (2*budget) j k z
  else none

def Evaluated (f : Header) (p : Steps) (h : World) (r : Literal) (m : ObjectId) (w : World) :=
  ∃ x t a u i v j y k z, RegExpBorrowedText.Prepared f h r x t ∧ Resolved t fromSites ∧
    RegExpTextClone.Started x t f.input a u ∧ Collected a u i v ∧ LocalConstant p.input i ∧
    Projected p.left i v j y ∧ LocalConstant p.first j ∧
    Projected p.right i y k z ∧ LocalConstant p.second k ∧ Concatenated j k z m w

theorem evaluated (ok : evaluate f p h r = some (m,w)) : Evaluated f p h r m w := by
  obtain ⟨⟨x,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next found =>
    obtain ⟨⟨a,u⟩,start,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨i,v⟩,drain,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨j,y⟩,left,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨k,z⟩,right,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨x,t,a,u,i,v,j,y,k,z,RegExpBorrowedText.prepared ready,resolved found,
      RegExpTextClone.started start,collected drain,local_const _ _,projected left,local_const _ _,
      projected right,local_const _ _,concatenated last⟩
  next => cases rest

end JsProof.Test262.RegExpTextCollect
