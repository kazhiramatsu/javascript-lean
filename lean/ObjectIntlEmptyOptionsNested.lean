import ObjectIntlEmptyOptionsFresh
import ObjectDefineOwn
import ObjectIntlDigitsRules

/-!
ECMA-402 §18.1.1. RelativeTimeFormat constructs NumberFormat with a
fresh null-prototype options object carrying only the resolved numbering
system, then PluralRules without options. No inherited getter participates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Values (Text)
open Options (field)
open Options.Record (string)
variable {S : Type}

def key := field "numberingSystem"
def bag (nu : Text) := ({} : Object).put key (.fresh (string nu))
def pack (h : Heap S) (nu : Text) := (h.allocate (bag nu)).2

def option (nu : Text) (k : Key) : Value := if k = key then string nu else .undef

theorem embedded (h : Heap S) (call : Calls S) (nu : Text) (k : Key) :
    Get call (pack h nu) h.nodes.length k (.object h.nodes.length) 2
      (.normal (option nu k),pack h nu) := by
  have node : (pack h nu).node h.nodes.length = some (bag nu) := h.node_allocate _
  unfold option
  by_cases equal : k = key
  · rw [ite_eq_left equal,equal]
    exact ⟨some ⟨_,.fresh (string nu)⟩,.own node (Object.own_put _ _ _),.data⟩
  · rw [ite_eq_right equal]
    have absent : (bag nu).own k = none := by
      rw [bag,Object.own_put_other _ equal]
      rfl
    exact ⟨none,.missing node absent rfl,.absent⟩

def numeric {S} (h : Heap S) (nu : Text) : Heap S :=
  ((pack h nu).allocate {}).2

structure Inner (h : Heap S) (nu : Text) : Prop where
  creates : Properties.Applied {} key (.full (.fresh (string nu))) (bag nu)
  numberBag : ∀ ops : Assign.Ops S, (Options.Site.mk .number false).prepare ops (pack h nu)
    (.object h.nodes.length) = some ⟨.normal h.nodes.length,pack h nu,[]⟩
  reads : ∀ call k, Get call (pack h nu) h.nodes.length k (.object h.nodes.length) 2
    (.normal (option nu k),pack h nu)
  digits : Digits.Evaluated {} .decimal (.ok ⟨some ⟨0,3⟩,none,1,.auto⟩)
  plural : Clean .plural (numeric h nu)
  stored : ∀ old, initialized (register old (pack h nu).nodes.length .number)
    "NumberFormat" (.object (pack h nu).nodes.length) = true

theorem inner (h : Heap S) (nu : Text) : Inner h nu :=
  ⟨Properties.define_iff.mp rfl,fun ops => Options.Site.object _ ops _ _,
    fun call => embedded _ call _,Digits.evaluated (by kernel_rfl),
    clean (by intro q;cases q) _,fun old => initialized_here old _ .number⟩

end JsProof.Objects.Intl.EmptyOptions
