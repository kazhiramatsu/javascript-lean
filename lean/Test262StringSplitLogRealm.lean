import Test262StringSplitInputs
import Test262StringSplitEffect
import Test262StringNormalArgument
import ObjectArrayLogAppend

/-! A fresh Script global and real log array. Its inherited push and
join methods occupy distinct identities in the same realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)
open BoxedBrand (link)
open StringNormalArgument (joinOps)

structure Program where
  name : String
  subject : Text
  delimiterNote : Text
  delimiter : Text
  limitNote : Text
  limit : Nat
  glue : Text
  expected : Text
  deriving Lean.ToExpr

def base := StringSplitInputs.initial.nodes.length
def pushId := base+1
def joinId := base+2

def initial : World :=
  let h := StringSplitInputs.initial
  let a := ((h.node 1).getD {}).put Assign.lengthKey (Arrays.lengthDesc 0 true)
  let t := h.setNode 1 ((a.put (key "push") (link pushId)).put (key "join") (link joinId))
  {t with nodes := t.nodes ++ [proto 0,proto base,proto base]}

def refs (name : String) (i f : ObjectId) (method : String) : List Lookup :=
  [⟨global,key name,.object i⟩,⟨i,key method,.object f⟩]

def start (name : String) : Option (ObjectId × World) := do
  let u ← GlobalVar.introduce global initial (key name)
  let (i,t) ← allocate u []
  return (i,← GlobalVar.place global t (key name) (.object i))

def Started (name : String) (i : ObjectId) (t : World) :=
  ∃ h u, (∀ strict, GlobalVar.Introduced global strict initial (key name) h) ∧
    Allocated h [] i u ∧ (∀ strict, GlobalVar.Placed global getter strict u (key name) (.object i) t)

theorem started (ok : start name = some (i,t)) : Started name i t := by
  obtain ⟨h,made,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,array,next⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp next
  cases done
  exact ⟨h,u,GlobalVar.introduced made,allocated array,GlobalVar.placed _ seen⟩

def push (name : String) (i : ObjectId) (note : Text) (h : World) : Option World := do
  guard (resolve h (refs name i pushId "push"))
  ArrayLog.push joinOps.base h i note

def Pushed (name : String) (i : ObjectId) (note : Text) (h t : World) :=
  Resolved h (refs name i pushId "push") ∧ ArrayLog.Pushed joinOps.base h i note t

theorem pushed (ok : push name i note h = some t) : Pushed name i note h t := by
  obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨resolved (GeneratorMeta.guarded read),ArrayLog.pushed done⟩

end JsProof.Test262.StringSplitLog
