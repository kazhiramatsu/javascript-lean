import ObjectTemporalTargetDerived
import ObjectClassDefine

/-!
An anonymous zero-arity ordinary function has an own prototype, but its
bound wrapper is constructible without one. Object.defineProperty creates
a non-enumerable, non-configurable getter on the wrapper. All initial heap
nodes and Temporal payloads are preserved.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)
open ConstructorRealm (protoKey)
variable {S : Type} {w t u : World S} {v : Payload} {base parentId c p i : ObjectId}

def emptyFunction (fnProto ownProto : ObjectId) : Object :=
  { prototype := some fnProto
    properties := [(BoundProperties.lengthKey,BoundProperties.length 0),
      (BoundProperties.nameKey,BoundProperties.name []),
      (protoKey,.data (.object ownProto) true false false)] }

def boundFunction (fnProto : ObjectId) := BoundProperties.make (some fnProto) 0 0 []

def traps (g : ObjectId) := Descriptor.accessor (some g) none false false

def Captured (fnProto f b : ObjectId) (w : World S) :=
  ∃ x, w.heap.node f = some (emptyFunction fnProto x) ∧
    Get plain w.heap f BoundProperties.lengthKey (.object f) 1
      (.normal (.primitive (.number (.ofNat 0))),w.heap) ∧
    Get plain w.heap f BoundProperties.nameKey (.object f) 1
      (.normal (.primitive (.text [])),w.heap) ∧
    w.heap.node b = some (boundFunction fnProto) ∧
    (boundFunction fnProto).own protoKey = none ∧
    ClassDefinition.Constructible (.bound .ordinary)

structure Prepared (w : World S) (fnProto f b g : ObjectId) (t : World S) : Prop where
  steps : ∃ a, Captured fnProto f b a ∧
    a.heap.node g = some {prototype := some fnProto} ∧
    ClassDefinition.Defined a.heap b protoKey (traps g) t.heap
  target : t.heap.node b = some ((boundFunction fnProto).put protoKey (traps g))
  accessor : t.heap.node g = some {prototype := some fnProto}
  absent : w.heap.node b = none
  original : w.extendsHeap t

theorem prepare (fnProto : ObjectId) (w : World S) :
    ∃ f b g t, Prepared w fnProto f b g t := by
  let x := w.heap.nodes.length
  let z := w.push {} none
  let f := z.heap.nodes.length
  let first := emptyFunction fnProto x
  let h := z.push first none
  let b := h.heap.nodes.length
  let next := boundFunction fnProto
  let l := h.push next none
  let g := l.heap.nodes.length
  let getter : Object := {prototype := some fnProto}
  let a := l.push getter none
  obtain ⟨_,_,_,wz⟩ := World.push_state w {} none
  obtain ⟨_,named,_,zh⟩ := World.push_state z first none
  obtain ⟨free,bound,_,hl⟩ := World.push_state h next none
  obtain ⟨fresh,node,_,la⟩ := World.push_state l getter none
  have wh := World.append wz zh
  have ha := World.append hl la
  have target : a.heap.node b = some next := (la.2 _ _ bound).1
  have original : a.heap.node f = some first := (ha.2 _ _ named).1
  have missing : next.own protoKey = none :=
    BoundProperties.no_prototype_property (some fnProto) 0 0 []
  have captured : Captured fnProto f b a := by
    refine ⟨x,original,?_,?_,target,missing,.bound .ordinary⟩
    · exact ⟨_,.own original (by rfl),.data⟩
    · exact ⟨_,.own original (by rfl),.data⟩
  have install := ClassDefinition.creates (d := traps g) target missing rfl
  let out := next.put protoKey (traps g)
  let t := {a with heap := a.heap.setNode b out}
  have no : g ≠ b := by
    intro same
    have old : l.heap.node b = some next := bound
    rw [← same,fresh] at old
    cases old
  have absent : w.heap.node b = none := by
    cases old : w.heap.node b with
    | none => rfl
    | some o =>
      have taken : h.heap.node b = some o := (wh.2 _ _ old).1
      rw [free] at taken
      cases taken
  refine ⟨f,b,g,t,⟨a,captured,node,install⟩,Heap.node_setNode target out,?_,absent,?_⟩
  · exact (Heap.node_setNode_other a.heap no out).trans node
  · refine ⟨rfl,?_⟩
    intro i o had
    have diff : i ≠ b := by
      intro eq
      rw [eq,absent] at had
      cases had
    obtain ⟨still,slots⟩ := (World.append wh ha).2 _ _ had
    exact ⟨(Heap.node_setNode_other a.heap diff out).trans still,slots⟩

end JsProof.Objects.Temporal.Target
