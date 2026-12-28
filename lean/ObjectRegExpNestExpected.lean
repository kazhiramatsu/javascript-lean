import ObjectRegExpNestPush

/-! The expected and actual array paths are independent. On the
expected path the named assignments create fresh data properties.
On the actual path all visible descriptors come from RegExpBuiltinExec. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNest
open Values (Text)
open Assign (lengthKey)
open RegExpUnit (indexKey inputKey)
open Arrays (maxLength lengthDesc)

def zero := Value.primitive (.number (.ofNat 0))
def indexed (o : Object) := o.put indexKey (.fresh zero)
def metadata (s : Text) (o : Object) := (indexed o).put inputKey (.fresh (value s))

structure Observed (s : Text) (n : Nat) (o : Object) : Prop where
  length : o.own lengthKey = some (lengthDesc n true)
  index : o.own indexKey = some (.fresh zero)
  input : o.own inputKey = some (.fresh (value s))
  item : ∀ i, i < n → o.own (Assign.indexKey i) = some (.fresh (value s))

theorem named {o : Object} {k : Key} (name : k.arrayIndex = none) (openObject : o.extensible = true)
    (free : o.own k = none) (n : Nat) (v : Value) :
    Arrays.writeElement o n true k v = (true,o.put k (.fresh v)) := by
  have outside : Arrays.eligible n k = false := by
    rw [Arrays.eligible,name];rfl
  apply Arrays.write_existing true outside
  rw [Object.replacement,free,openObject];rfl

theorem Dense.writes (old : Dense s n o) :
    Arrays.writeElement o n true indexKey zero = (true,indexed o) ∧
    Arrays.writeElement (indexed o) n true inputKey (value s) = (true,metadata s o) := by
  have prior : (indexed o).own inputKey = none := by
    rw [indexed,Object.own_put_other _ (show inputKey ≠ indexKey by decide)]
    exact old.free _ rfl (by decide)
  exact ⟨named rfl old.openObject (old.free _ rfl (by decide)) _ _,
    named (o:=indexed o) (k:=inputKey) rfl old.openObject prior _ _⟩

theorem Dense.fields (old : Dense s n o) (small : n ≤ maxLength) :
    Observed s n (metadata s o) := by
  unfold metadata indexed
  constructor
  · rw [Object.own_put_other _ (show lengthKey ≠ inputKey by decide),
      Object.own_put_other _ (show lengthKey ≠ indexKey by decide),old.length]
  · rw [Object.own_put_other _ (show indexKey ≠ inputKey by decide),Object.own_put]
  · exact Object.own_put ..
  · intro i lt
    have bound := Nat.lt_of_lt_of_le lt small
    rw [Object.own_put_other _ (RegExpCore.disjoint bound (k:=inputKey) rfl),
      Object.own_put_other _ (RegExpCore.disjoint bound (k:=indexKey) rfl),old.item _ lt]

theorem fields (s : Text) (small : n < maxLength) (proto : ObjectId) :
    Observed s (n+1) (RegExpCore.array proto s n (result s n)) := by
  have actual := RegExpCore.entries small proto s (result s n)
  refine ⟨actual.length,actual.index,actual.input,?_⟩
  intro i lt
  cases i with
  | zero =>
    have first := actual.full
    rw [full] at first
    exact first
  | succ i =>
    have bound := Nat.lt_of_succ_lt_succ lt
    have next := actual.numbered i bound
    rw [numbered _ bound] at next
    exact next

end JsProof.Objects.RegExpNest
