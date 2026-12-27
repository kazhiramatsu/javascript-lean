import ObjectClassHeritage
import ObjectDefineProperty
import ObjectRules

/-!
Class method and field installation use ordinary own-property
definition. An inherited throwing setter would be reached by Set.
These lemmas keep the two operations and their effects distinct.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

open Properties (Fields Applies applyOne applyOne_iff)

variable {S : Type}

def install (h : Heap S) (id : ObjectId) (k : Key) (d : Descriptor) :
    Option (Outcome S Value) :=
  applyOne .object h id k (.full d)

def Defined (h : Heap S) (id : ObjectId) (k : Key) (d : Descriptor) (t : Heap S) : Prop :=
  Applies .object h id k (.full d) (.normal (.object id),t)

def method (fn : ObjectId) : Descriptor := .data (.object fn) true false true

variable {h t u : Heap S} {id fn parent setter fuel : ObjectId} {k : Key}
  {d : Descriptor} {o : Object} {g : Option ObjectId} {enum config : Bool}

theorem install_iff :
    install h id k d = some (.normal (.object id),t) ↔ Defined h id k d t := applyOne_iff

theorem creates (node : h.node id = some o) (absent : o.own k = none)
    (active : o.extensible = true) :
    Defined h id k d (h.setNode id (o.put k d)) := by
  apply Properties.Applies.write node
  apply Properties.define_iff.mp
  apply (Properties.create_iff absent).mpr
  exact ⟨Properties.full_valid _,active,by rw [Properties.full_complete]⟩

theorem Defined.effect (ok : Defined h id k d t) :
    (∃ o, t.node id = some o ∧ o.own k = some d) ∧
    t.extra = h.extra ∧ ∀ j, j ≠ id → t.node j = h.node j := by
  change Applies .object h id k (.full d) (Properties.Method.result id true .object,t) at ok
  obtain ⟨before,after,_,applied,found,_⟩ := ok.success
  refine ⟨⟨after,found,?_⟩,ok.frame⟩
  obtain ⟨next,allowed,own⟩ := applied.result
  unfold Properties.Allowed at allowed
  cases hist : before.own k with
  | none =>
    rw [hist] at allowed
    have eq : d = next := (Properties.full_complete d).symm.trans allowed.2.2
    exact eq ▸ own
  | some old =>
    rw [hist] at allowed
    have eq : d = next := (Properties.full_merge old d).symm.trans allowed.2.2
    exact eq ▸ own

theorem Defined.get (ok : Defined h id k (.data v w e c) t)
    (call : Calls S) (receiver : Value) (n : Nat) :
    Get call t id k receiver (n+1) (.normal v,t) := by
  obtain ⟨⟨_,node,own⟩,_⟩ := ok.effect
  exact ⟨_,.own node own,.data⟩

theorem inherited_setter
    (hit : Search h id k fuel (some ⟨parent,.accessor g (some setter) enum config⟩))
    {call : Calls S} {v err : Value}
    (throws : call setter (.object id) [v] h = (.throwValue err,u)) :
    Set call h id k v (.object id) fuel (.throwValue err,u) := by
  have writes := Write.setter (call := call) (h := h) (k := k) (v := v)
    (this := .object id) (s := setter) (g := g) (e := enum) (c := config)
  rw [throws] at writes
  exact ⟨_,hit,writes⟩

theorem inherited_definition
    (node : h.node id = some o) (absent : o.own k = none)
    (active : o.extensible = true)
    (hit : Search h id k fuel (some ⟨parent,.accessor g (some setter) enum config⟩))
    {call : Calls S} {err : Value}
    (throws : call setter (.object id) [.object fn] h = (.throwValue err,u)) :
    Defined h id k (method fn) (h.setNode id (o.put k (method fn))) ∧
    Set call h id k (.object fn) (.object id) fuel (.throwValue err,u) :=
  ⟨creates node absent active,inherited_setter hit throws⟩

end JsProof.Objects.ClassDefinition
