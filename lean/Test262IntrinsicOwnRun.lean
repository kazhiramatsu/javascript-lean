import Test262IntrinsicOwnObserve
import Test262IntrinsicOwnSites

/-!
Execute on every ordinary heap representing the queried intrinsic slot.
The premises describe the state after declaration instantiation, before either
var initializer. Result publication and alias initialization are actual writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Program.check (p : Program) : Bool :=
  p.separate && !p.checks.isEmpty && p.origin.any fun o =>
    p.checks.all (Assertion.check p.site o.shape.sample)

def Program.Approved (p : Program) : Prop :=
  p.separate = true ∧ p.checks.isEmpty = false ∧ ∃ origin, p.origin = some origin ∧
    p.checks.all (Assertion.check p.site origin.shape.sample) = true

theorem check_iff {p : Program} : p.check = true ↔ p.Approved := by
  rw [Program.check,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨sep,seen⟩,ok⟩
    refine ⟨sep,(Bool.not_eq_true' _).mp seen,?_⟩
    cases hit : p.origin with
    | none => rw [hit] at ok; cases ok
    | some o => rw [hit] at ok; exact ⟨o,rfl,ok⟩
  · rintro ⟨sep,seen,origin,found,ok⟩
    exact ⟨⟨sep,(Bool.not_eq_true' _).mpr seen⟩,by rw [found];exact ok⟩

def Executed {S : Type} (p : Program) (callable : ObjectId → Prop) (h : Heap S)
    (gl i proto : ObjectId) (d : Descriptor) : Prop :=
  ∃ before j allocated after,
    Aliased p h before gl ∧
    getOwnDescriptor before i proto p.site.key = some (.normal (.object j),allocated) ∧
    Fresh before allocated proto j d ∧ j ≠ i ∧ j ≠ gl ∧
    Published allocated after gl p.localKey (.object j) ∧
    Reads after gl p.localKey (.object j) ∧
    Available p after gl ∧ HasSlot after i p.site.key d ∧
    after.node j = some (materialize proto d) ∧
    Observed p.site callable after i j p.checks

def Program.Executes (p : Program) (shape : Shape) : Prop :=
  ∀ (T : Type) (callable : ObjectId → Prop) (h : Heap T) (gl i proto : ObjectId)
    (d : Descriptor), Declared p h gl → HasSlot h i p.site.key d →
      shape.Matches d → WellFormed callable d → Executed p callable h gl i proto d

theorem executes {p : Program} {shape : Shape} (sep : p.separate = true)
    (all : p.checks.all (Assertion.check p.site shape.sample) = true) :
    p.Executes shape := by
  intro T callable h gl i proto d vars own matched valid
  obtain ⟨before,aliases,available,bound,found⟩ := alias_binding sep vars own
  obtain ⟨holder,node,present⟩ := found
  obtain ⟨glob,globalNode,writable⟩ := bound
  obtain ⟨j,allocated,result,fresh⟩ := returned node present proto
  obtain ⟨after,pub⟩ := publish
    (show HasSlot allocated gl p.localKey (slot .undef) from
      ⟨glob,fresh.preserves globalNode,writable⟩) (.object j)
  have distinct := fresh.distinct globalNode
  have kept := pub.frame distinct fresh.result
  have different : p.site.key ≠ p.localKey := of_decide_eq_true (Bool.and_eq_true_iff.mp sep).1
  have actual : HasSlot after i p.site.key d :=
    pub.retained different ⟨holder,fresh.preserves node,present⟩
  exact ⟨before,j,allocated,after,aliases,result,fresh,fresh.distinct node,distinct,
    pub,pub.ready.read,available.post sep fresh pub,actual,kept,
    observed matched actual kept valid all⟩

def Program.Success (p : Program) : Prop :=
  p.checks.isEmpty = false ∧ p.separate = true ∧
    ∃ o, p.origin = some o ∧ p.Executes o.shape

theorem Program.Approved.success {p : Program} (ok : p.Approved) : p.Success := by
  obtain ⟨sep,seen,o,found,tests⟩ := ok
  exact ⟨seen,sep,o,found,executes sep tests⟩
end JsProof.Test262.IntrinsicOwn
