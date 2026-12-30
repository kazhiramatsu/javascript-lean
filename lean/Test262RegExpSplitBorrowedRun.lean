import Test262RegExpSplitBorrowedClone

/-! Resolve the borrowed method and the receiver before dispatch.
Then allocate the expected literal and read length and each index
through the shared compareArray relation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitBorrowed
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpGroupView (checkArray ComparedTo compared)
open StringMatchIterator (ctor)
open RegExpSplitRealm (initial loan)

def path (x : Site) := loan ++ [RegExpBirth.lookup x.p.name x.id]

def run (p : Program) : Option World := do
  let (x,h) ← prepare p
  if resolve h (path x) then
    let (i,t) ← RegExpSplitCollect.run (ops x) h x.id p.subject .undef
    if (t.node i).isSome then checkArray t i p.expected else none
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ x h i t w, Prepared p x h ∧ Resolved h (path x) ∧
    RegExpSplit.Applied (ops x) h (.object x.id) (text p.subject) .undef (.normal (.object i),t) ∧
    (∃ u f v m y, SpeciesConstructor.Selected (ops x).realm.species h x.id (.normal ctor,u) ∧
      RegExpFlags.Accessed (ops x).realm.species.getter (ops x).realm.flagsGetter
        (ops x).realm.species.fuel u x.id Strings.Protocol.flags (.normal (text f),v) ∧
      Built x v (RegExpSplit.sticky f) m y ∧
      RegExpSplit.Collected (ops x) p.subject f .undef m y (.normal (.object i),t)) ∧
    RegExpArrayResult.Classified 1 i t ∧ ComparedTo t i p.expected w

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok;cases ok
  | some w =>
    unfold run at hr
    obtain ⟨⟨x,h⟩,beginning,hr⟩ := Assign.bind_some_iff.mp hr
    dsimp only at hr
    split at hr
    case isFalse => cases hr
    rename_i found
    obtain ⟨⟨i,t⟩,ran,hr⟩ := Assign.bind_some_iff.mp hr
    dsimp only at hr
    split at hr
    case isFalse => cases hr
    rename_i existsNode
    obtain ⟨⟨c,u,f,v,m,y,pick,flags,createdEq,collect⟩,step⟩ :=
      RegExpSplitCollect.executed ran
    obtain ⟨same,_,proof⟩ := built (x := x) createdEq
    subst c
    cases node : t.node i with
    | none => rw [node] at existsNode; cases existsNode
    | some =>
      exact ⟨x,h,i,t,w,prepared beginning,resolved found,step,⟨u,f,v,m,y,pick,flags,proof,collect⟩,
        RegExpSplit.classified step node,compared hr⟩

end JsProof.Test262.RegExpSplitBorrowed
