import Test262RegExpPastEndMessages
import ObjectArrayCreate

/-! Allocate the literal after all three matchers. The index loop reads
its actual length and own numeric properties from the same array. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open Arrays (Slots maxLength)
open Assign (indexKey lengthKey)

def cells (ns : List Number) : Slots := ns.map fun n => some (number n)
def table (ns : List Number) := Arrays.build (some 1) ns.length (cells ns)
def address := base.nodes.length
def world (ns : List Number) := stable [table ns]

theorem built {ns : List Number} (small : ns.length ≤ maxLength) :
    Arrays.literal (some 1) (cells ns) = some (table ns) ∧
    base.node address = none ∧
    base.allocate (table ns) = (address,world ns) ∧ (world ns).node address = some (table ns) := by
  have size : (cells ns).length = ns.length := by rw [cells,List.length_map]
  rw [Arrays.literal,size,ite_eq_left small]
  exact ⟨rfl,rfl,rfl,rfl⟩

def Reads (ns : List Number) (k : Key) (v : Number) :=
  Get getter (world ns) address k (.object address) 1 (.normal (number v),world ns)

theorem data {ns : List Number} {k : Key} {v : Number} {w e c : Bool}
    (own : (table ns).own k = some (.data (number v) w e c)) : Reads ns k v := by
  unfold Reads
  apply get_iff.mpr
  have node : (world ns).node address = some (table ns) := rfl
  rw [Objects.get,Objects.search,node]
  dsimp only
  rw [own]
  rfl

theorem extent (ns : List Number) : Reads ns lengthKey (.ofNat ns.length) :=
  data (w:=true) (e:=false) (c:=false) rfl

theorem present {ns : List Number} (atHead : ns.drop i = v :: rest) :
    Arrays.slot (cells ns) i = some (number v) := by
  induction i generalizing ns with
  | zero =>
    rw [List.drop_zero] at atHead
    cases atHead
    rfl
  | succ i ih =>
    cases ns with
    | nil => cases atHead
    | cons n ns => exact ih atHead

theorem entry {ns : List Number} (small : ns.length ≤ maxLength) (idx : i < ns.length)
    (atHead : ns.drop i = v :: rest) : Reads ns (indexKey i) v := by
  have desc := Arrays.literal_slot (built small).1 i (Nat.lt_of_lt_of_le idx small)
  rw [present atHead] at desc
  exact data (w:=true) (e:=true) (c:=true) desc

end JsProof.Test262.RegExpPastEnd
