import Test262RegExpNewTargetRealm

/-! Script declaration instantiation and the three initial assignments.
The method definition allocates its function after creating the
ordinary flags object and installs an own data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)

def source (p : Program) : RegExpModifier.Source := ⟨⟨p.source,none⟩,false⟩

def conversion := GeneratorMeta.fn functionPrototype "toString" 0

def optionObject (i : ObjectId) :=
  proto 0 [(Conversion.toStringKey,.fresh (.object i))]

def pair (h : World) : ObjectId × ObjectId × World :=
  let (i,t) := h.allocate (proto 0)
  let (j,u) := t.allocate conversion
  (i,j,u.setNode i (optionObject j))

def Pair (h : World) (i j : ObjectId) (u : World) :=
  ∃ t v, h.allocate (proto 0) = (i,t) ∧ t.allocate conversion = (j,v) ∧
    i ≠ j ∧ v.setNode i (optionObject j) = u ∧
    u.node i = some (optionObject j) ∧ u.node j = some conversion

theorem paired {h : World} : Pair h (pair h).1 (pair h).2.1 (pair h).2.2 := by
  let i := h.nodes.length
  let t := (h.allocate (proto 0)).2
  let j := t.nodes.length
  let u := (t.allocate conversion).2
  have ne : i ≠ j := by
    change h.nodes.length ≠ (h.nodes ++ [proto 0]).length
    rw [List.length_append]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have here : u.node i = some (proto 0) :=
    Heap.allocate_preserves (h.node_allocate _) _
  refine ⟨t,u,rfl,rfl,ne,rfl,Heap.node_setNode here _,?_⟩
  exact (Heap.node_setNode_other _ (Ne.symm ne) _).trans (t.node_allocate _)

def prepare (p : Program) : Option (Origin × World) := do
  let h ← declare initial p.names
  let t ← place h p.signal (flagValue p.before)
  let (rule,i,r) ← RegExpModifier.createRx ⟨t,{}⟩ (source p)
  let u ← place r.heap p.original (.object i)
  let (j,k,v) := pair u
  let w ← place v p.optionName (.object j)
  return (⟨i,k,j,rule⟩,w)

def Prepared (p : Program) (x : Origin) (w : World) :=
  ∃ h t r u v, (∀ mode, RegExpCursorStore.Declared mode initial p.names h) ∧
    Placed h p.signal (flagValue p.before) t ∧
    RegExpModifier.Entered ⟨t,{}⟩ (source p) x.rule x.old r ∧
    Placed r.heap p.original (.object x.old) u ∧ Pair u x.flags x.translate v ∧
    Placed v p.optionName (.object x.flags) w

theorem prepared (ok : prepare p = some (x,w)) : Prepared p x w := by
  obtain ⟨h,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨⟨q,i,r⟩,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨u,g,j⟩ := Assign.bind_some_iff.mp f
  obtain ⟨w,k,last⟩ := Assign.bind_some_iff.mp j
  cases last
  exact ⟨h,t,r,u,_,declared a,placed c,RegExpModifier.entered e,placed g,paired,placed k⟩

end JsProof.Test262.RegExpNewTarget
