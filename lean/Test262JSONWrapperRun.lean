import Test262JSONWrapperRoot

/-! Bind the source's type, own keys, extensibility and descriptor
claims to the captured wrapper and the complete helper operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONWrapper
open Objects
open Values (Text)
open GeneratorMeta (V Store)

structure Program where
  source : Text
  tag : Text
  count : Nat
  value : Nat
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def expected (p : Program) := Objects.Value.primitive (.number (.ofNat p.value))
def choose (p : Program) := Classes.Fields.trial (some (.natural p.value)) (expected p)
def result (input : Store) (v : V) : State :=
  ⟨input.nodes ++ [Reviver.root 0 v],some input.nodes.length⟩

def Inspected (p : Program) (s : State) (i : ObjectId) : Prop :=
  ∃ o, s.extra = some i ∧ s.node i = some o ∧
    p.tag = GeneratorMeta.ascii "object" ∧
    (∀ r, Lineage.objectGet r s (.object i) = some (.normal (.object 0),s)) ∧
    o.ownKeys = [empty] ∧ o.ownKeys.length = p.count ∧ o.extensible = true ∧
    o.own empty = some (.data (expected p) p.writable p.enumerable p.configurable) ∧
    ∃ trial out, choose p = some trial ∧
      JSONProbe.Tested setter false s i empty (expected p) trial out ∧
      out.extra = s.extra ∧ ∀ j, j ≠ i → out.node j = s.node j

def claims (p : Program) : Bool :=
  decide (p.tag = GeneratorMeta.ascii "object") && decide (p.count = 1) &&
    p.writable && p.enumerable && p.configurable && (choose p).isSome

theorem inspected {p} (ok : claims p = true) (input : Store) :
    Inspected p (result input (expected p)) input.nodes.length := by
  obtain ⟨first,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,c⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨first,e⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨first,w⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨tag,n⟩ := Bool.and_eq_true_iff.mp first
  let s := result input (expected p)
  have node : s.node input.nodes.length = some (Reviver.root 0 (expected p)) :=
    Heap.node_allocate (JSONReviver.initial input (some input.nodes.length)) _
  have own : (Reviver.root 0 (expected p)).own empty = some (.fresh (expected p)) :=
    Object.own_put _ _ _
  refine ⟨_,rfl,node,of_decide_eq_true tag,?_,rfl,(of_decide_eq_true n).symm,rfl,?_,?_⟩
  · intro r
    rw [Lineage.object_agrees,Lineage.reflectGet,Lineage.direct,node]
    rfl
  · rw [w,e,c]
    exact own
  · cases chosen : choose p with
    | none => rw [chosen] at test; cases test
    | some trial =>
      obtain ⟨out,helper,localState,frame⟩ := JSONProbe.tested node own rfl chosen setter false
      exact ⟨trial,out,rfl,helper,localState,frame⟩

def check (p : Program) :=
  claims p && (JSONLive.parse live p.source).any fun pair => decide (pair.1 = expected p)

def Verified (p : Program) :=
  Objects.Properties.Applied {} empty {setter := some (some 2)} parent ∧
    ∃ input, JSONGrammar.Valid p.source ∧ JSONAmbient.Actual live p.source (expected p) input ∧
      Reviver.Both (world input) 64 0 (JSONReviver.initial input (none : Option ObjectId))
        (expected p) (.normal .undef,result input (expected p)) ∧
      Inspected p (result input (expected p)) input.nodes.length

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨claim,parsed⟩ := Bool.and_eq_true_iff.mp ok
  cases body : JSONLive.parse live p.source with
  | none => rw [body] at parsed; cases parsed
  | some pair =>
    obtain ⟨v,input⟩ := pair
    rw [body] at parsed
    have eq : v = expected p := of_decide_eq_true parsed
    subst v
    obtain ⟨valid,actual⟩ := JSONLive.parsed body
    exact ⟨setter_installed,input,valid,actual,wrapped,inspected claim input⟩

end JsProof.Test262.JSONWrapper
