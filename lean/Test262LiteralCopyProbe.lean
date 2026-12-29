import Test262LiteralCopyProxy
import Test262ClassProbe

/-!
The helper tests a fresh ordinary data property, reads it, probes enumeration, writes a distinct trial, restores, and finally deletes it. A symbol is checked by propertyIsEnumerable and own membership without requiring for-in traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Objects
open GeneratorMeta (V key num str flag ascii unpack repack)
open Values (Text)
open Classes.WithProperties (trial trial_different)

def enumerable (h : Store) (i : ObjectId) (k : Key) : Prop :=
  (∃ o d, h.node i = some o ∧ o.own k = some d ∧ d.enumerable = true) ∧
    match k with
    | .symbol _ => True
    | .string _ => Test262.Properties.Enumerates h i k

def update (h : Store) (o : Object) (k : Key) (v temp : V) : Store :=
  let changed := o.put k (.fresh temp)
  let restored := changed.put k (.fresh v)
  let ready := (h.setNode dest changed).setNode dest restored
  ready.setNode dest (restored.erase k)

def verify (h : Store) (k : Key) (v : V) : Option Store := do
  let o ← h.node dest
  guard (o.own k = some (.fresh v))
  let test ← trial v
  pure (update h o k v test)

def Checked (h : Store) (k : Key) (v : V) (t : Store) :=
  ∃ o test ready r f, h.node dest = some o ∧ o.own k = some (.fresh v) ∧
    Get calls h dest k (.object dest) 1 (.normal v,h) ∧ enumerable h dest k ∧
    trial v = some test ∧ v ≠ test ∧ Test262.Properties.WriteProbe calls h dest k v test true ready ∧
    ready.node dest = some r ∧ r.own k = some (.fresh v) ∧
    Test262.Properties.delete ready dest k = some (.normal true,t) ∧
    t.node dest = some f ∧ f.own k = none

theorem verified {h k v t} (ok : verify h k v = some t) :
    Checked h k v t ∧ t.extra = h.extra := by
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,matched,ok⟩ := unpack ok
  obtain ⟨test,chosen,ok⟩ := unpack ok
  cases ok
  have own : o.own k = some (.fresh v) := by
    by_cases eq : o.own k = some (.fresh v)
    · exact eq
    · rw [guard,ite_eq_right eq] at matched; cases matched
  let c := o.put k (.fresh test)
  let changed := h.setNode dest c
  let r := c.put k (.fresh v)
  let ready := changed.setNode dest r
  have vis : enumerable h dest k := by
    refine ⟨⟨_,_,node,own,rfl⟩,?_⟩
    cases k with
    | symbol => trivial
    | string => exact Test262.Properties.Enumerates.own node own rfl
  have next : changed.node dest = some c := Heap.node_setNode node _
  have hit : c.own k = some (.fresh test) := o.own_put _ _
  have back : ready.node dest = some r := Heap.node_setNode next _
  have again : r.own k = some (.fresh v) := c.own_put _ _
  have writes : Test262.Properties.WriteProbe calls h dest k v test true ready :=
    ⟨changed,test,⟨_,.own node own,.data (.replace node own)⟩,
      ⟨_,.own next hit,.data⟩,(Test262.Properties.same_iff _ _).mpr rfl,
      .inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩
  obtain ⟨deleted,last,missing⟩ := Test262.Properties.delete_present back again rfl
  exact ⟨⟨o,test,ready,r,_,node,own,⟨_,.own node own,.data⟩,vis,chosen,trial_different chosen,
    writes,back,again,deleted,last,missing⟩,rfl⟩

def verifyAll (v : V) (h : Store) : List Key → Option Store
  | [] => some h
  | k::ks => do verifyAll v (← verify h k v) ks

inductive Checks (v : V) : Store → List Key → Store → Prop where
  | done : Checks v h [] h
  | step {h k u t ks} : Checked h k v u → Checks v u ks t → Checks v h (k::ks) t

theorem checked_all {v h ks t} (ok : verifyAll v h ks = some t) :
    Checks v h ks t ∧ t.extra = h.extra := by
  induction ks generalizing h with
  | nil => cases ok; exact ⟨.done,rfl⟩
  | cons k ks ih =>
    obtain ⟨u,step,tail⟩ := unpack ok
    obtain ⟨one,here⟩ := verified step
    obtain ⟨two,next⟩ := ih tail
    exact ⟨.step one two,next.trans here⟩

end JsProof.Test262.LiteralCopy
