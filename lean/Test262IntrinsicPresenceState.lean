import Test262OwnCheckCall
import Test262IntrinsicOwnSites

/-! Direct calls on pristine intrinsic objects. The inventory supplies
a positive own-property witness, including the descriptor attributes.
An entry absent from this partial inventory gives no negative fact. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntrinsicPresence
open Objects
open IntrinsicOwn (Address Shape Origin)
open OwnCheck (API)
open GeneratorMeta (key str flag)

structure Program where
  site : Address
  enumerable : Bool
  expected : Bool
  deriving Repr, Lean.ToExpr

def Program.api (p : Program) : API :=
  if p.enumerable then .propertyIsEnumerable else .hasOwnProperty

def directOwner : List String → Bool
  | [owner,"prototype"] => ["Date","Number","Boolean","RegExp","Error"].contains owner
  | [owner] => ["Math","JSON","Reflect","Atomics"].contains owner
  | _ => false

def check (p : Program) : Bool :=
  directOwner p.site.owner && decide (key p.api.name ≠ p.site.key) &&
  (IntrinsicOwn.lookup p.site).any fun src =>
    decide (OwnCheck.Probe.answer p.api (some src.shape.sample) = p.expected)

def receiver := OwnCheck.initial.nodes.length

def image (site : Address) (d : Descriptor) :=
  ({prototype := some OwnCheck.objectProto} : Object).put site.key d

def state (site : Address) (d : Descriptor) := (OwnCheck.initial.allocate (image site d)).2

theorem stored (site : Address) (d : Descriptor) :
    (state site d).node receiver = some (image site d) ∧
    (image site d).own site.key = some d :=
  ⟨Heap.node_allocate _ _,Object.own_put _ _ _⟩

def Inherited (p : Program) (s : OwnCheck.State) : Prop :=
  Search s receiver (key p.api.name) 2
    (some ⟨OwnCheck.objectProto,.data (.object p.api.id) true false true⟩)

theorem inherited {p : Program} (d : Descriptor)
    (other : key p.api.name ≠ p.site.key) : Inherited p (state p.site d) := by
  refine Search.parent (stored p.site d).1 ?_ rfl ?_
  · exact Object.own_put_other _ other _
  · apply search_iff.mpr
    unfold Program.api
    cases p.enumerable <;> rfl

theorem shape_agrees {shape : Shape} {d : Descriptor} (api : API)
    (same : shape.Matches d) :
    OwnCheck.Probe.answer api (some d) = OwnCheck.Probe.answer api (some shape.sample) := by
  cases shape with
  | data => obtain ⟨_,rfl⟩ := same; cases api <;> rfl
  | getter => obtain ⟨_,rfl⟩ := same; cases api <;> rfl

end JsProof.Test262.IntrinsicPresence
