import Test262GeneratorMetaRealm
import Test262StringSplitOrder
import Test262StringPatternSyntax
import Test262RegExpGroupViewArrays
import ObjectCompoundBinary

/-! A declaration creates a constructor and its prototype. The
assignment to the prototype is inherited by the new instance, whose
constructor body installs two fresh ordinary function objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitConstruct
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey)

open RegExpMatch (Lookup)
open RegExpMatchReject (put written)

def functionPrototype := StringSplit.initial.nodes.length
def ctor := functionPrototype+1
def base := functionPrototype+2

def realm (name : String) : World :=
  let h := StringSplit.initial
  {h with nodes := h.nodes ++ [proto 0,GeneratorMeta.fn functionPrototype name 1
    [GeneratorMeta.link base true],proto 0 [(key "constructor",BoxedBrand.link ctor)]]}

def prototypePath : Lookup := ⟨ctor,key "prototype",.object base⟩
def fn := GeneratorMeta.fn functionPrototype "" 0

def assign (h : World) (i : ObjectId) (k : Key) : Option (ObjectId × World) := do
  let (j,t) := h.allocate fn
  return (j,← put t i k (.object j))

def Assigned (h : World) (i : ObjectId) (k : Key) (j : ObjectId) (u : World) :=
  ∃ t, h.allocate fn = (j,t) ∧ h.node j = none ∧ t.node j = some fn ∧
    Set getter t i k (.object j) (.object i) 3 (.normal true,u)

theorem assigned (ok : assign h i k = some (j,u)) : Assigned h i k j u := by
  unfold assign at ok
  obtain ⟨_,p,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,rfl,h.allocate_fresh fn,h.node_allocate _,written p⟩

structure Captured where
  owner : ObjectId
  stringify : ObjectId
  valueOf : ObjectId
  param : Datum
  suffix : Text

def construct (name : String) (arg : Datum) (suffix : Text) : Option (Captured × World) := do
  guard (prototypePath.check (realm name))
  let t ← StringSplit.copy (realm name) base
  guard (prototypePath.check t)
  let (i,u) := t.allocate (proto base)
  let (s,v) ← assign u i Conversion.toStringKey
  let (n,w) ← assign v i Conversion.valueOfKey
  guard (decide (s ≠ n))
  return (⟨i,s,n,arg,suffix⟩,w)

def Constructed (name : String) (arg : Datum) (suffix : Text) (x : Captured) (w : World) :=
  prototypePath.Read (realm name) ∧ ∃ t u v, StringSplit.Copied (realm name) base t ∧
    prototypePath.Read t ∧ t.allocate (proto base) = (x.owner,u) ∧ t.node x.owner = none ∧
    u.node x.owner = some (proto base) ∧
    Assigned u x.owner Conversion.toStringKey x.stringify v ∧
    Assigned v x.owner Conversion.valueOfKey x.valueOf w ∧
    x.stringify ≠ x.valueOf ∧ x.param = arg ∧ x.suffix = suffix

theorem constructed (ok : construct name arg suffix = some (x,w)) :
    Constructed name arg suffix x w := by
  unfold construct at ok
  obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,copy,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,v⟩,saved,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,later,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ne,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨Lookup.read (GeneratorMeta.guarded before),t,_,v,StringSplit.copied copy,
    Lookup.read (GeneratorMeta.guarded lookup),rfl,t.allocate_fresh (proto base),
    t.node_allocate _,assigned saved,assigned later,of_decide_eq_true (GeneratorMeta.guarded ne),
    rfl,rfl⟩

end JsProof.Test262.StringSplitConstruct
