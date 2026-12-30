import Test262StringPatternOrderRun
import Test262StringPatternTemplateRun
import Test262StringRoundMVRead
import ObjectHasInstance

/-! A numeric argument to new Object is converted to its Number
wrapper. The direct Number constructor has the same slots. The
borrowed method is installed on different prototype objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)

open RegExpMatch (Lookup resolve Resolved)
open StringScripts (proto)

inductive Site where
  | search
  | replacement
  deriving Lean.ToExpr

def typeCtor := StringPatternBorrow.initial.nodes.length
def typePrototype := typeCtor+1

def initial : World :=
  let h := StringPatternBorrow.initial
  let g := ((h.node globalId).getD {}).put (key "TypeError") (BoxedBrand.link typeCtor)
  let a := h.setNode globalId g
  {a with nodes := a.nodes ++ [StringPatternBorrow.ctor typePrototype,proto 0]}

def base : Site → ObjectId
  | .search => 0
  | .replacement => numberProto

def paths : Site → List Lookup
  | .search => [⟨globalId,key "Object",.object objectId⟩,
    ⟨objectId,key "prototype",.object 0⟩]
  | .replacement => numbers

def boxed (h : World) (n : Number) := StringScripts.simple (.boxed (.datum (.number n))) h

theorem fresh_number (h : World) (n : Number) :
    ∃ t, boxed h n = some (.object h.nodes.length,t) ∧ h.node h.nodes.length = none ∧
    t.node h.nodes.length = some (proto numberProto) ∧
    t.extra.wrappers = (h.nodes.length,.primitive (.number n)) :: h.extra.wrappers :=
  ⟨_,rfl,h.allocate_fresh (proto numberProto),h.node_allocate (proto numberProto),rfl⟩

def borrow (a : Site) (h : World) (l : RoundMV.Literal) : Option (ObjectId × World) := do
  guard (resolve h (paths a))
  let n ← RoundMV.evaluate l
  let (.object i,t) ← boxed h n | none
  return (i,← StringPatternBorrow.install t (base a) .replace)

def Borrowed (a : Site) (h : World) (l : RoundMV.Literal) (i : ObjectId) (u : World) :=
  Resolved h (paths a) ∧ ∃ n t, RoundMV.Stable l n ∧
    boxed h n = some (.object i,t) ∧ StringPatternBorrow.Installed t (base a) .replace u

theorem borrowed (ok : borrow a h l = some (i,u)) : Borrowed a h l i u := by
  obtain ⟨_,look,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨n,num,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object j =>
    obtain ⟨_,placed,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨RegExpMatch.resolved (GeneratorMeta.guarded look),n,t,RoundMV.evaluate_iff.mp num,
      made,StringPatternBorrow.installed placed⟩
  | _ => cases rest

def receiver (i : ObjectId) : Frame := ⟨.object i,i,none⟩

end JsProof.Test262.StringReplaceCoerce
