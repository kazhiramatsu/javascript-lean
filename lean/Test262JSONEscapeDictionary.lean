import ObjectForInExact
import Test262JSONStringify

/-! Recover all names of a static escape dictionary from an ordinary
object. Require agreement of own enumerable key order and the for-in
walk, including the prototype chain. Own data descriptors give both
the Object.values projection and any later subscript read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONEscapeDictionary
open Objects
open Values (Text)
open JSONStringRealm (State initial)
open JSONStringValue (Term evaluate)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

abbrev Entries := List (Text × Text)

def record (xs : Entries) : Term :=
  .record (xs.map fun (k,v) => (k,.literal (.plain (.text v))))

def keys (xs : Entries) := xs.map Prod.fst

def fits (o : Object) (p : Text × Text) : Bool :=
  decide (o.own (.string p.1) = some (.fresh (.primitive (.text p.2))))

def setup (xs : Entries) : Option State := do
  let (.object i,h) ← evaluate initial (record xs) | none
  let o ← h.node i
  guard (decide (JSONReviver.collect o o.ownKeys = keys xs))
  guard (xs.all (fits o))
  let (labels,_) ← ForIn.run ForIn.still 257 h (ForIn.start i)
  guard (decide (labels = keys xs))
  return h

def Reads (h : State) (i : ObjectId) (o : Object) (p : Text × Text) :=
  o.own (.string p.1) = some (.fresh (.primitive (.text p.2))) ∧
  ∀ call receiver fuel, Get call h i (.string p.1) receiver (fuel+1) (.normal (.primitive (.text p.2)),h)

theorem reads {h : State} {i o p} (node : h.node i = some o) (ok : fits o p = true) :
    Reads h i o p := by
  have own := of_decide_eq_true ok
  refine ⟨own,?_⟩
  intro call receiver fuel
  apply get_iff.mpr
  rw [Objects.get,Objects.search,node]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [own]
  rfl

def Dictionary (xs : Entries) (h : State) :=
  ∃ i o, evaluate initial (record xs) = some (.object i,h) ∧ h.node i = some o ∧
    (keys xs).map (fun k => Objects.Value.primitive (.text k)) =
      o.ownKeys.filterMap (Enumerate.visible o) ∧
    ForIn.Walk ForIn.still h (ForIn.start i) (keys xs) h ∧
    (keys xs).Nodup ∧ (∀ k, k ∈ keys xs ↔ ForIn.Visible h (some i) k) ∧
    ∀ p ∈ xs, Reads h i o p

theorem obtained {xs s} (made : setup xs = some s) : Dictionary xs s := by
  unfold setup at made
  obtain ⟨⟨v,h⟩,created,more⟩ := bind_some_iff.mp made
  cases v with
  | primitive | symbol => cases more
  | object i =>
    obtain ⟨o,node,more⟩ := bind_some_iff.mp more
    obtain ⟨_,names,more⟩ := bind_some_iff.mp more
    obtain ⟨_,fields,more⟩ := bind_some_iff.mp more
    obtain ⟨⟨labels,t⟩,walk,more⟩ := bind_some_iff.mp more
    obtain ⟨_,same,last⟩ := bind_some_iff.mp more
    cases last
    have names := of_decide_eq_true (acceptedGuard names)
    have same := of_decide_eq_true (acceptedGuard same)
    rw [same] at walk
    have exactWalk := ForIn.sound walk
    obtain ⟨rfl,unique,complete⟩ := ForIn.Walk.exact i exactWalk
    refine ⟨i,o,created,node,?_,exactWalk,unique,complete,?_⟩
    · rw [← names]
      exact JSONReviver.collected ..
    · exact fun p mem => reads node ((Values.checked_all ..).mp (acceptedGuard fields) p mem)

end JsProof.Test262.JSONEscapeDictionary
