import Test262IntlStyleDigitsConstruct

/-!
ECMA-402 §16.3.2. Project only the two fraction digit properties.
Read resolvedOptions through the NumberFormat prototype, check the
initialized receiver, and return a distinct ordinary object on every
call. Both single-query and two-query cases use the same slot record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlStyleDigits
open Values Objects


open Objects.Intl.StyleDigits
open Objects.Intl.Format (natural)
open Objects.Intl.Digits (Limits)
open Objects.Intl.Options (field)
open IntlConstruction (access calls)
open GeneratorMeta (Store V)

def low := field "minimumFractionDigits"
def high := field "maximumFractionDigits"
def record (f : Limits) := (({prototype:=some 0} : Object).put low
  (.fresh (natural f.low))).put high (.fresh (natural f.high))
def branded : Intl.Slots := fun i family => decide (i = 18 ∧ family = "NumberFormat")

def resolved (f : Limits) (enabled : Bool) (h : Store) : Option (Outcome Unit V) :=
  Intl.Legacy.method Scene.ordinary enabled .number branded (.object 18) [] h fun _ _ u =>
    some (.normal (.object u.nodes.length),(u.allocate (record f)).2)

structure Reflected (f : Limits) (h : Store) : Prop where
  member : access h 18 (field "resolvedOptions") (.object IntlLegacy.resolvedId)
  invoked : ∀ enabled, resolved f enabled h = some (.normal (.object h.nodes.length),(h.allocate (record f)).2)
  fresh : h.node h.nodes.length = none
  allocated : (h.allocate (record f)).2.node h.nodes.length = some (record f)
  minimum : access (h.allocate (record f)).2 h.nodes.length low (natural f.low)
  maximum : access (h.allocate (record f)).2 h.nodes.length high (natural f.high)

def Ready (h : Store) := h.node 18 = some (ConstructorRealm.instanceObject IntlConstruction.proto) ∧
  h.node IntlConstruction.proto = some (IntlLegacy.parent .number)

theorem after (f : Limits) (h : Store) (ok : Ready h) : Ready (h.allocate (record f)).2 :=
  ⟨Heap.allocate_preserves ok.1 _,Heap.allocate_preserves ok.2 _⟩

theorem reflected (f : Limits) (h : Store) (ok : Ready h) : Reflected f h := by
  have find : (record f).own low = some (.fresh (natural f.low)) :=
    (Object.own_put_other _ (by decide : low ≠ high) _).trans (Object.own_put _ _ _)
  have made := Heap.node_allocate h (record f)
  have positive : 2 ≤ h.nodes.length := by
    have enough := Heap.node_lt ok.1
    exact Nat.le_trans (by decide : 2 ≤ 19) enough
  refine ⟨?_,?_,h.allocate_fresh (record f),made,?_,?_⟩
  · unfold access
    obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le positive
    rw [eq,Nat.add_comm]
    exact ⟨_,.parent ok.1 rfl rfl (.own ok.2 rfl),.data⟩
  · intro enabled
    cases enabled <;> rfl
  · unfold access
    change Get _ _ _ _ _ (h.nodes ++ [record f]).length _
    rw [List.length_append]
    exact ⟨_,.own made find,.data⟩
  · unfold access
    change Get _ _ _ _ _ (h.nodes ++ [record f]).length _
    rw [List.length_append]
    exact ⟨_,.own made (Object.own_put _ _ _),.data⟩

theorem ready (path : Scene.Request) (opts : Object) : Ready (Scene.stage path opts) := by
  cases path <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.IntlStyleDigits
