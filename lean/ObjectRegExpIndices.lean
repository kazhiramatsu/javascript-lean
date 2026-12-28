import ObjectRegExpIndexPairs

/-! Only unnamed groups. Allocate the container before any present
pair. After all indices have been installed, expose the container as
a fresh data property on the actual regexp result. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpIndices
open Values (Text)

def key := Key.string [105,110,100,105,99,101,115]

def initial (proto : ObjectId) (n : Nat) :=
  (Arrays.build (some proto) n []).put RegExpUnit.groupsKey (.fresh .undef)

variable {S : Type}

def attach (proto : ObjectId) (s : Text) (a : ObjectId)
    (rs : List (Option Span)) (h : Heap S) : Option (Heap S) := do
  if 0 < rs.length ∧ rs.length < Arrays.maxLength ∧ a < h.nodes.length then
    let (i,u) := h.allocate (initial proto rs.length)
    let v ← populate proto s i 0 u rs
    let o ← v.node a
    if o.extensible && (o.own key).isNone then
      some (v.setNode a (o.put key (.fresh (.object i))))
    else none
  else none

def Attached (proto : ObjectId) (s : Text) (a : ObjectId)
    (rs : List (Option Span)) (h t : Heap S) :=
  0 < rs.length ∧ rs.length < Arrays.maxLength ∧
  ∃ i u v o, a < i ∧ h.allocate (initial proto rs.length) = (i,u) ∧ h.node i = none ∧
    u.node i = some (initial proto rs.length) ∧ Populated proto s i 0 u rs v ∧
    v.node a = some o ∧ o.extensible = true ∧ o.own key = none ∧
    t = v.setNode a (o.put key (.fresh (.object i)))

theorem attached {h t : Heap S} (ok : attach proto s a rs h = some t) :
    Attached proto s a rs h t := by
  unfold attach at ok
  split at ok
  next small =>
    dsimp only at ok
    obtain ⟨v,done,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,found,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next good =>
      cases last
      obtain ⟨ext,absent⟩ := Bool.and_eq_true_iff.mp good
      refine ⟨small.1,small.2.1,_,_,v,o,small.2.2,rfl,h.allocate_fresh (initial proto rs.length),
        h.node_allocate (initial proto rs.length),populate_iff.mp done,found,ext,?_,rfl⟩
      cases hit : o.own key with
      | none => rfl
      | some => rw [hit] at absent;cases absent
    next => cases last
  next => cases ok

end JsProof.Objects.RegExpIndices
