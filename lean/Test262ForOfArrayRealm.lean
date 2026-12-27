import Test262ForOfRead
import ObjectArrayDefine
import ObjectArrayCreate
import ObjectRules

/-!
The projection retains the actual prototype chain for indexed reads.
An absent slot and an own undefined value have different descriptors.
The getter scenario uses DefineOwnProperty on an initially empty array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
open JsProof.Objects.Assign (indexKey lengthKey)
abbrev Slots := Objects.Arrays.Slots
abbrev Atom := Objects.Value

def number (i : Nat) : Atom := .primitive (.number (.ofNat i))

structure Getter where
  identity : Objects.ObjectId
  receiver : Atom
  arguments : List Atom
  deriving DecidableEq, Lean.ToExpr

abbrev Store := Objects.Heap (List Getter)

/-- Fresh ordinary Array, its intrinsic prototype and Object.prototype.
Only array indices and length can be accessed. -/
def realm (o : Objects.Object) : Store :=
  ⟨[o,{ prototype := some 2 },{},{},{}],[]⟩

def access : Objects.Descriptor := .accessor (some 3) none false false

def receiver : Atom := .object 0

def error : Atom := .object 4

def calls : Objects.Calls (List Getter) :=
  fun g r args h => (.throwValue error,{ h with extra := h.extra ++ [⟨g,r,args⟩] })

def failure (o : Objects.Object) : Store :=
  { realm o with extra := [⟨3,receiver,[]⟩] }

def Literal (xs : Slots) (o : Objects.Object) :=
  Objects.Arrays.literal (some 1) xs = some o

theorem build {xs : Slots} (small : xs.length ≤ Objects.Arrays.maxLength) :
    Literal xs (Objects.Arrays.build (some 1) xs.length xs) := by
  rw [Literal,Objects.Arrays.literal,ite_eq_left small]

def Read (o : Objects.Object) (i : Nat) :=
  Objects.Get calls (realm o) 0 (indexKey i) receiver 3

theorem hole {o : Objects.Object} {i}
    (prototype : o.prototype = some 1) (missing : o.own (indexKey i) = none) :
    Read o i (.normal .undef,realm o) :=
  ⟨none,.parent rfl missing prototype (.parent rfl rfl rfl (.missing rfl rfl rfl)),.absent⟩

theorem data {o : Objects.Object} {i v}
    (hit : o.own (indexKey i) = some (.fresh v)) : Read o i (.normal v,realm o) :=
  ⟨some ⟨0,.fresh v⟩,.own rfl hit,.data⟩

theorem slot_read {xs o i cell} (literal : Literal xs o)
    (idx : i < Objects.Arrays.maxLength) (atSlot : Objects.Arrays.slot xs i = cell) :
    Read o i (.normal (cell.getD .undef),realm o) := by
  have own := Objects.Arrays.literal_slot literal i idx
  rw [atSlot] at own
  cases cell with
  | none => exact hole (Objects.Arrays.literal_length literal).2 own
  | some v => exact data own

theorem read_executable {o i out} (h : Read o i out) :
    Objects.get calls (realm o) 0 (indexKey i) receiver 3 = some out :=
  Objects.get_iff.mp h

theorem getter {o : Objects.Object} {i}
    (hit : o.own (indexKey i) = some access) :
    Read o i (.throwValue error,failure o) :=
  ⟨some ⟨0,access⟩,.own rfl hit,.getter⟩

def empty := Objects.Arrays.build (some 1) 0 []
def install := Objects.Arrays.defineSlot empty 0 true (indexKey 0) access

theorem installed {o} (ok : install = some o) :
    Objects.Arrays.lengthOf o = some (1,true) ∧
      o.own (indexKey 0) = some access ∧ Read o 0 (.throwValue error,failure o) := by
  have hit := Objects.Arrays.defined_slot ok
  have len : Objects.Arrays.lengthOf empty = some (0,true) :=
    Objects.Arrays.build_length _ _ (by decide)
  have idx : (indexKey 0).arrayIndex = some 0 := rfl
  exact ⟨Objects.Arrays.defined_length ok idx len,hit,getter hit⟩

end JsProof.Test262.ForOf.Sparse
