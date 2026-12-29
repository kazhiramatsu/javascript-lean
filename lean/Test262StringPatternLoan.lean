import Test262StringPatternCursorWrite

/-! Borrowing String methods either assigns directly to a new wrapper
or assigns to Number.prototype. In the latter case the eventual method
lookup begins on that prototype, with the original primitive receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.StringPatternBorrow
open Objects
open StringScripts (World getter proto)
open RegExpMatch (Lookup)
open RegExpIterator (functionPrototype globalId)
open PrimitiveHome (key)

def numberProto : ObjectId := 10
def first := StringPattern.initial.nodes.length
def numberId := first
def booleanId := first+1
def objectId := first+2
def replaceId := first+3

def ctor (i : ObjectId) := proto functionPrototype
  [(key "prototype",.data (.object i) false false false)]

def initial : World :=
  let h := StringPattern.initial
  let g := (h.node globalId).getD {}
  let gs := ((g.put (key "Number") (BoxedBrand.link numberId)).put
    (key "Boolean") (BoxedBrand.link booleanId)).put (key "Object") (BoxedBrand.link objectId)
  let o := (h.node StringPattern.stringProto).getD {}
  let p := o.put (key "replace") (BoxedBrand.link replaceId)
  let t := (h.setNode globalId gs).setNode StringPattern.stringProto p
  {t with nodes := t.nodes ++ [ctor numberProto,ctor 7,ctor 0,proto functionPrototype]}

inductive Method where
  | pattern (m : StringPattern.Method)
  | replace
  deriving Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .pattern m => m.name
  | .replace => "replace"

def Method.owner : Method → ObjectId
  | .pattern m => m.owner
  | .replace => replaceId

def Method.paths (m : Method) : List Lookup :=
  StringPattern.constructor ++ [⟨StringPattern.stringProto,key m.name,.object m.owner⟩]

def numbers : List Lookup :=
  [⟨globalId,key "Number",.object numberId⟩,⟨numberId,key "prototype",.object numberProto⟩]

def install (h : World) (i : ObjectId) (m : Method) : Option World := do
  guard (RegExpMatch.resolve h m.paths)
  RegExpMatchReject.put h i (key m.name) (.object m.owner)

def Installed (h : World) (i : ObjectId) (m : Method) (t : World) :=
  RegExpMatch.Resolved h m.paths ∧
    Objects.Set getter h i (key m.name) (.object m.owner) (.object i) 3 (.normal true,t)

theorem installed (ok : install h i m = some t) : Installed h i m t := by
  obtain ⟨_,found,put⟩ := Assign.bind_some_iff.mp ok
  exact ⟨RegExpMatch.resolved (GeneratorMeta.guarded found),RegExpMatchReject.written put⟩

structure Frame where
  receiver : Objects.Value
  base : ObjectId
  prior : Option RegExpProtocol.Instance

def select (f : Frame) (m : Method) (h : World) : Option World := do
  let (.normal (.object got),t) ← get getter h f.base (key m.name) f.receiver 3 | none
  guard (decide (got = m.owner))
  return t

def Selected (f : Frame) (m : Method) (h t : World) :=
  Get getter h f.base (key m.name) f.receiver 3 (.normal (.object m.owner),t)

theorem selected (ok : select f m h = some t) : Selected f m h t := by
  obtain ⟨⟨c,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp rest
      have eq : i = m.owner := of_decide_eq_true (GeneratorMeta.guarded found)
      subst i;cases done;exact get_iff.mpr read
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternBorrow
