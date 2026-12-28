import Test262DescriptorMirrorExec

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (Store V boolean)

inductive Probe where
  | self
  | contains (key : Key)
  | instanceOfObject
  | prototype
  | count (symbols : Bool)
  deriving Lean.ToExpr, Repr

def count (o : Object) (symbols : Bool) : Nat :=
  if symbols then (o.ownKeys.filterMap Enumerate.onlySymbols).length
  else (Enumerate.stringsOf false o).length

def inspect (h : Store) (i : ObjectId) : Probe → Option V
  | .self => some (.object i)
  | .contains k => do
    let hit ← search h i k h.nodes.length
    return boolean hit.isSome
  | .instanceOfObject => do
    return boolean (← Lineage.contains h i DescriptorScripts.root)
  | .prototype => do
    let o ← h.node i
    return (o.prototype.map Objects.Value.object).getD (.primitive .null)
  | .count symbols => do
    let o ← h.node i
    let n := count o symbols
    guard (decide (n < 4294967296))
    return .primitive (.number (.ofNat n))

theorem presence {h i k v} (ok : inspect h i (.contains k) = some v) :
    ∃ hit, Search h i k h.nodes.length hit ∧ v = boolean hit.isSome := by
  rw [inspect] at ok
  obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨_,search_iff.mpr seen,rfl⟩

theorem inherits {h i v} (ok : inspect h i .instanceOfObject = some v) :
    ∃ b, v = boolean b ∧ (b = true ↔ Reach h i DescriptorScripts.root) := by
  rw [inspect] at ok
  obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨_,rfl,Lineage.contains_iff seen⟩

theorem counted {h i symbols v} (ok : inspect h i (.count symbols) = some v) :
    ∃ o, h.node i = some o ∧ count o symbols < 4294967296 ∧
      v = .primitive (.number (.ofNat (count o symbols))) := by
  rw [inspect] at ok
  obtain ⟨_,seen,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨small,eq⟩ := DescriptorScripts.guard_then.mp tail
  cases eq
  exact ⟨_,seen,of_decide_eq_true small,rfl⟩

structure Query where
  subject : Subject
  probe : Probe
  deriving Lean.ToExpr, Repr

def query (h : Store) (q : Query) : Option (V × Store) := do
  let (i,t) ← resolve h q.subject
  return (← inspect t i q.probe,t)

def Answered (h : Store) (q : Query) (v : V) (t : Store) :=
  ∃ i, resolve h q.subject = some (i,t) ∧ inspect t i q.probe = some v

theorem query_iff {h q v t} : query h q = some (v,t) ↔ Answered h q v t := by
  unfold query
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,subject,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,probe,eq⟩ := Assign.bind_some_iff.mp more
    cases eq
    exact ⟨_,subject,probe⟩
  · rintro ⟨_,subject,probe⟩
    exact Assign.bind_some_iff.mpr ⟨_,subject,Assign.bind_some_iff.mpr ⟨_,probe,rfl⟩⟩

end JsProof.Test262.DescriptorMirror
