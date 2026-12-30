import ObjectGlobalVarWrite
import Test262RegExpCompileCommit
import Test262RegExpSubstitutionRun
import Test262RegExpExecSequence

/-! A realm with both protocol symbols, the Annex B method and
array iteration. The three Script variables share the ordinary
global object across all loop and following statements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpProtocol (Kind)
open RegExpIterator (symbolId)
open IteratorObjects (iteratorKey nextKey)
open BoxedBrand (link)
open RegExpRecompile (allocate Allocated allocated)

def owner := RegExpRecompile.initial.heap.nodes.length
def valuesId := owner + 1
def nextId := owner + 2

def initial : World :=
  let h := RegExpRecompile.initial.heap
  let o := (h.node symbolId).getD {}
  let a := RegExpProtocol.add o .replace
  let arr := proto 0 [(Assign.lengthKey,Arrays.lengthDesc 0 true),
    (key "values",link valuesId),(iteratorKey,link valuesId)]
  let t := (h.setNode symbolId a).setNode 1 arr
  let it := proto RegExpIterator.base [(nextKey,link nextId)]
  {t with nodes := t.nodes ++ [it,proto functionPrototype,IteratorObjects.method functionPrototype]}

def values (i : ObjectId) : Lookup := ⟨i,iteratorKey,.object valuesId⟩
def nextMethod (i : ObjectId) : Lookup := ⟨i,nextKey,.object nextId⟩

theorem linked :
    Resolved initial (Kind.matches.path StringFlags.prototype) ∧
    Resolved initial (Kind.replace.path StringFlags.prototype) ∧
    (values 1).Read initial ∧ (nextMethod owner).Read initial ∧
    (RegExpRecompile.method StringFlags.prototype).Read initial :=
  ⟨resolved rfl,resolved rfl,Lookup.read rfl,Lookup.read rfl,Lookup.read rfl⟩

structure Names where
  flag : String
  receiver : String
  result : String
  deriving Lean.ToExpr

def declare (n : Names) : Option World := do
  let h ← GlobalVar.introduce globalId initial (key n.flag)
  let t ← GlobalVar.introduce globalId h (key n.receiver)
  GlobalVar.introduce globalId t (key n.result)

def Declared (n : Names) (t : World) := ∃ h u, ∀ strict,
  GlobalVar.Introduced globalId strict initial (key n.flag) h ∧
  GlobalVar.Introduced globalId strict h (key n.receiver) u ∧
  GlobalVar.Introduced globalId strict u (key n.result) t

theorem declared (ok : declare n = some t) : Declared n t := by
  unfold declare at ok
  obtain ⟨h,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,two,three⟩ := Assign.bind_some_iff.mp rest
  exact ⟨h,u,fun q => ⟨GlobalVar.introduced one q,GlobalVar.introduced two q,
    GlobalVar.introduced three q⟩⟩

def place (h : World) (n : String) (v : Objects.Value) : Option World := do
  let o ← h.node globalId
  let some (.data old ..) := o.own (key n) | none
  GlobalVar.write globalId h (key n) old v
def Placed (h : World) (n : String) (v : Objects.Value) (t : World) :=
  ∃ old, ∀ strict, GlobalVar.Assigned globalId StringScripts.getter strict h (key n) old v t

theorem placed (ok : place h n v = some t) : Placed h n v t := by
  unfold place at ok
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next => exact ⟨_,GlobalVar.assigned StringScripts.getter tail⟩
  next => cases tail

def construct (name : String) (s f : Text) (h : World) : Option (ObjectId × Machine) := do
  let (i,m) ← allocate ⟨h,fun _ => none⟩ true ⟨s,f⟩
  let t ← place m.heap name (.object i)
  return (i,{m with heap := t})

def Constructed (name : String) (s f : Text) (h : World) (i : ObjectId) (m : Machine) :=
  ∃ u, Allocated ⟨h,fun _ => none⟩ true ⟨s,f⟩ i u ∧ Placed u.heap name (.object i) m.heap ∧
    m.slots = u.slots

theorem constructed (ok : construct name s f h = some (i,m)) : Constructed name s f h i m := by
  unfold construct at ok
  obtain ⟨⟨_,u⟩,made,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  exact ⟨u,allocated made,placed set,rfl⟩

end JsProof.Test262.RegExpLiveCursor
