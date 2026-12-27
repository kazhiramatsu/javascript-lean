import ObjectArraySort
import Test262JoinSplit

/-! Two distinct native slots and a closed comparison domain.
Default comparison is lexicographic by UTF-16 code unit. Subtraction
comparators only admit exact finite integers bounded by 2^52, so even
the difference is exact. Either sign of a zero comparison is a tie. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SortScripts
open Objects Values ArraySort

abbrev V := Objects.Value
abbrev State := SearchEffects.State
abbrev Realm := SearchEffects.Realm
abbrev Term := SearchEffects.Term
abbrev Fault := SearchEffects.Fault
abbrev Property := SearchScripts.Property
abbrev Input := SearchScripts.Input
abbrev Printer := JoinScripts.Printer

def name : Method → String
  | .sort => "sort"
  | .toSorted => "toSorted"

def key (m : Method) := Key.string (Assignments.ascii (name m))

def slot : Method → ObjectId
  | .sort => EditScripts.initial.nodes.length
  | .toSorted => EditScripts.initial.nodes.length + 1

def addMethod (h : Realm) (m : Method) : Realm :=
  let (i,t) := h.allocate (CallbackScripts.routine 1)
  let a := (t.node ArrayScripts.arrayProto).getD {}
  t.setNode ArrayScripts.arrayProto (a.put (key m) (.data (.object i) true false true))

def initial : Realm := addMethod (addMethod EditScripts.initial .sort) .toSorted

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",name m] ⟨["Array","prototype"],name m,name m,1⟩ := by
  cases m <;> rfl

set_option maxHeartbeats 1400000 in
theorem installed (m : Method) :
    search initial ArrayScripts.arrayProto (key m) 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object (slot m)) true false true⟩) ∧
    initial.node (slot m) = some (CallbackScripts.routine 1) := by
  cases m <;> exact ⟨rfl,rfl⟩

def textKey (print : Printer) : Keyer
  | .primitive .undef => some .undef
  | .primitive (.number n) => (print n).map SortKey.text
  | v => (CallbackScripts.stringPart v).map SortKey.text

def direction (descending : Bool) (z : Int) := if descending then -z else z

def numericKey (descending : Bool) : Keyer
  | .primitive .undef => some .undef
  | .primitive (.number x) => do
    let z ← CallbackScripts.integer x
    guard (z.natAbs ≤ 2^52)
    return .numeric (direction descending z)
  | _ => none

-- CompareArrayElements handles undefined before calling a user function.
-- A comparator whose non-undefined branch returns 0 therefore ties all
-- defined entries, even if its two undefined branches return nonzero.
def tieKey : Keyer
  | .primitive .undef => some .undef
  | _ => some (.numeric 0)

theorem tieKey_defined (v : V) (defined : v ≠ .undef) :
    tieKey v = some (.numeric 0) := by
  cases v with
  | object | symbol => rfl
  | primitive d => cases d <;> first | rfl | exact False.elim (defined rfl)

theorem undefined_last (k : SortKey) : le k .undef = true := by cases k <;> rfl

theorem undefined_only (k : SortKey) : le .undef k = true ↔ k = .undef := by
  cases k <;> constructor <;> intro eq <;> first | rfl | cases eq

theorem utf16_lex (print : Printer) (s : Text) :
    textKey print (.primitive (.text s)) = some (.text s) := rfl

theorem equal_key (print : Printer) :
    textKey print (.primitive (.flag true)) =
    textKey print (.primitive (.text (Assignments.ascii "true"))) := rfl

theorem exact_difference {x y : Int} (a : x.natAbs ≤ 2^52) (b : y.natAbs ≤ 2^52) :
    (x-y).natAbs ≤ 2^53 :=
  Nat.le_trans (Int.natAbs_sub_le x y) (Nat.add_le_add a b)

theorem subtraction_order {x y : Int} (a : x.natAbs ≤ 2^52) (b : y.natAbs ≤ 2^52) :
    le (.numeric x) (.numeric y) = (Number.ofInt (x-y)).le (Number.ofInt 0) := by
  rw [Number.int_le (exact_difference a b) (by decide)]
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (Int.sub_nonpos_of_le (of_decide_eq_true h)),
    fun h => decide_eq_true (Int.le_of_sub_nonpos (of_decide_eq_true h))⟩

theorem reversed_order {x y : Int} (a : x.natAbs ≤ 2^52) (b : y.natAbs ≤ 2^52) :
    le (.numeric (-x)) (.numeric (-y)) = (Number.ofInt (y-x)).le (Number.ofInt 0) := by
  rw [← subtraction_order b a]
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (Int.le_of_neg_le_neg (of_decide_eq_true h)),
    fun h => decide_eq_true (Int.neg_le_neg (of_decide_eq_true h))⟩

end JsProof.Test262.SortScripts
