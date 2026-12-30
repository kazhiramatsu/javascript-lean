import ObjectIntlSubclassMethodRealm
import ObjectBoundForward

/-!
The compare and format getters capture the actual receiver. Their
fallback path is unreachable on these branded receivers. PluralRules
uses an ordinary method and an explicit bind with zero bound arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SubclassMethod
open Subclass (Memory method proto)
open Temporal.Target (prototypeObject plain)
open ConstructorRealm (instanceObject)
open Options (field)

def getter (s : Bound.Service) (legacy : Bool) (fallback : Bound.Fallback) : Calls Bound.Data :=
  fun _ this _ h => Bound.getter s 1 legacy fallback this h

def left (s : Bound.Service) (xs : List Value) :=
  (Bound.create s 2 ⟨(realm (.getter s) xs).nodes,{}⟩).2

def right (s : Bound.Service) (xs : List Value) :=
  (Bound.create s 12 ⟨(formation (.getter s) xs).heap.nodes,
    (Bound.remember s 1 10 (left s xs)).2.extra⟩).2

def Captures (s : Bound.Service) (instanceId functionId fuel : Nat)
    (h : Bound.State) (projected : Memory) :=
  h.nodes = projected.nodes ∧ h.extra.instances instanceId = some ⟨s,none⟩ ∧
  (Bound.remember s 1 instanceId h).2.extra.captures functionId = some (s,instanceId) ∧
  ∀ legacy fallback, Get (getter s legacy fallback) h instanceId (field s.key) (.object instanceId)
    fuel (.normal (.object functionId),(Bound.remember s 1 instanceId h).2)

theorem captures (s : Bound.Service) (items : List Value) :
    Captures s 10 11 2 (left s items) (direct (.getter s) items) ∧
    Captures s 14 15 3 (right s items) (derived (.getter s) items) := by
  have early : (left s items).extra.instances 10 = some ⟨s,none⟩ := rfl
  have late : (right s items).extra.instances 14 = some ⟨s,none⟩ := rfl
  constructor
  · refine ⟨rfl,early,(Bound.remembered s 1 10 (left s items)).2.2.2.1,?_⟩
    intro legacy fallback
    refine ⟨some ⟨2,.accessor (some 4) none false true⟩,
      .parent (o:=instanceObject 2) rfl rfl rfl
        (.own (o:=proto s.key true) rfl (Object.own_put _ _ _)),?_⟩
    change Read _ _ _ _ (.normal (.object (Bound.remember s 1 10 (left s items)).1),_)
    rw [← Bound.first early 1 legacy fallback]
    exact .getter
  · refine ⟨rfl,late,(Bound.remembered s 1 14 (right s items)).2.2.2.1,?_⟩
    intro legacy fallback
    have missing : (prototypeObject 2 13).own (field s.key) = none := by cases s <;> rfl
    refine ⟨some ⟨2,.accessor (some 4) none false true⟩,
      .parent (o:=instanceObject 12) rfl rfl rfl
        (.parent (o:=prototypeObject 2 13) rfl missing rfl
          (.own (o:=proto s.key true) rfl (Object.own_put _ _ _))),?_⟩
    change Read _ _ _ _ (.normal (.object (Bound.remember s 1 14 (right s items)).1),_)
    rw [← Bound.first late 1 legacy fallback]
    exact .getter

def binding (i : Nat) : BoundForward.Binding := ⟨4,.object i,[]⟩

def Selected (h : Memory) (id fuel : Nat) :=
  Get plain h id (field "select") (.object id) fuel (.normal (.object 4),h) ∧
  Get plain h 4 (field "bind") (.object 4) 2 (.normal (.object 5),h) ∧
  ∀ (call : BoundForward.Call Unit) self args,
    (binding id).invoke call h self args = call h 4 (.object id) args

theorem selected (items : List Value) :
    Selected (direct .plural items) 10 2 ∧ Selected (derived .plural items) 14 3 := by
  have base : (proto "select" false).own (field "select") =
      some (.data (.object 4) true false true) := Object.own_put _ _ _
  have bind : funProto.own (field "bind") = some (.data (.object 5) true false true) :=
    Object.own_put _ _ _
  constructor
  · exact ⟨⟨_,.parent (o:=instanceObject 2) rfl rfl rfl (.own (o:=proto "select" false)
        rfl base),.data⟩,
      ⟨_,.parent (o:=method) rfl rfl rfl (.own (o:=funProto) rfl bind),.data⟩,
      fun _ _ _ => rfl⟩
  · exact ⟨⟨_,.parent (o:=instanceObject 12) rfl rfl rfl
        (.parent (o:=prototypeObject 2 13) rfl rfl rfl
          (.own (o:=proto "select" false) rfl base)),.data⟩,
      ⟨_,.parent (o:=method) rfl rfl rfl (.own (o:=funProto) rfl bind),.data⟩,
      fun _ _ _ => rfl⟩

end JsProof.Objects.Intl.SubclassMethod
