import ObjectRegExpSearch

/-! ECMA-262 (2025) §22.2.7.2 steps 19–34 without named groups
or indices. A missing capture is an own data property whose value is
undefined. Numeric keys precede the named properties in OwnPropertyKeys.
The returned state stores the input and the actual first matching index. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text)
open RegExpUnit (indexKey inputKey groupsKey)
open Arrays (Slots maxLength)

def Cursor.value (x : Cursor) (i : Nat) : Value :=
  match x.slot i with
  | some s => .primitive (.text s)
  | none => .undef

def cells (x : Cursor) (base : Nat) : Nat → Slots
  | 0 => []
  | n+1 => some (x.value base) :: cells x (base+1) n

def Hit.full (a : Hit) := Value.primitive (.text (a.start.substring a.stop))
def Hit.values (a : Hit) (n : Nat) : Slots := some a.full :: cells a.stop 1 n

def array (proto : ObjectId) (s : Text) (n : Nat) (a : Hit) :=
  let o := Arrays.build (some proto) (n+1) (a.values n)
  let x := o.put indexKey (.fresh (.primitive (.number (.ofNat a.start.index))))
  let y := x.put inputKey (.fresh (.primitive (.text s)))
  y.put groupsKey (.fresh .undef)

theorem cells_length (x : Cursor) (base n : Nat) : (cells x base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => rw [cells,List.length_cons,ih]

theorem numbered (x : Cursor) (base : Nat) (lt : i < n) :
    Arrays.slot (cells x base n) i = some (x.value (base+i)) := by
  induction n generalizing i base with
  | zero => cases lt
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change Arrays.slot (cells x (base+1) n) i = _
      rw [ih (base+1) (Nat.lt_of_succ_lt_succ lt),Nat.succ_add,Nat.add_succ]

theorem disjoint (lt : i < maxLength) (name : Key.arrayIndex k = none) :
    Assign.indexKey i ≠ k := by
  intro eq
  rw [← eq,Arrays.indexKey_parses lt] at name
  cases name

theorem element (small : n < maxLength) (index : i ≤ n)
    (proto : ObjectId) (s : Text) (a : Hit) :
    (array proto s n a).own (Assign.indexKey i) =
      (Arrays.slot (a.values n) i).map Descriptor.fresh := by
  have lt := Nat.lt_of_le_of_lt index small
  have ok : (a.values n).length ≤ maxLength := by
    rw [Hit.values,List.length_cons,cells_length];exact small
  dsimp only [array]
  rw [Object.own_put_other _ (disjoint lt (k:=groupsKey) rfl),
    Object.own_put_other _ (disjoint lt (k:=inputKey) rfl),
    Object.own_put_other _ (disjoint lt (k:=indexKey) rfl)]
  exact Arrays.build_slot _ _ ok lt

structure Entries (o : Object) (s : Text) (n : Nat) (a : Hit) : Prop where
  length : o.own Assign.lengthKey = some (Arrays.lengthDesc (n+1) true)
  full : o.own RegExpExec.zeroKey = some (.fresh a.full)
  index : o.own indexKey = some (.fresh (.primitive (.number (.ofNat a.start.index))))
  input : o.own inputKey = some (.fresh (.primitive (.text s)))
  groups : o.own groupsKey = some (.fresh .undef)
  numbered : ∀ i, i < n → o.own (Assign.indexKey (i+1)) = some (.fresh (a.stop.value (i+1)))

theorem entries (small : n < maxLength) (proto : ObjectId) (s : Text) (a : Hit) :
    Entries (array proto s n a) s n a := by
  constructor
  · dsimp only [array]
    rw [Object.own_put_other _ (show Assign.lengthKey ≠ groupsKey by decide),
      Object.own_put_other _ (show Assign.lengthKey ≠ inputKey by decide),
      Object.own_put_other _ (show Assign.lengthKey ≠ indexKey by decide)]
    rfl
  · exact element small (Nat.zero_le _) proto s a
  · dsimp only [array]
    rw [Object.own_put_other _ (show indexKey ≠ groupsKey by decide),
      Object.own_put_other _ (show indexKey ≠ inputKey by decide),Object.own_put]
  · dsimp only [array]
    rw [Object.own_put_other _ (show inputKey ≠ groupsKey by decide),Object.own_put]
  · exact Object.own_put ..
  · intro i lt
    rw [element small lt,Hit.values,Arrays.slot,numbered _ _ lt,Nat.add_comm 1 i]
    rfl

variable {S : Type}
abbrev AnswerId := Option ObjectId

def materialize (proto : ObjectId) (s : Text) (n : Nat) (r : Result) (h : Heap S) :
    Outcome S AnswerId :=
  match r with
  | none => (.normal none,h)
  | some a =>
    let (i,t) := h.allocate (array proto s n a)
    (.normal (some i),t)

inductive Materialized (proto : ObjectId) (s : Text) (n : Nat) (h : Heap S) :
    Result → Outcome S AnswerId → Prop where
  | absent : Materialized proto s n h none (.normal none,h)
  | found : h.allocate (array proto s n a) = (i,t) → h.node i = none →
      t.node i = some (array proto s n a) → Entries (array proto s n a) s n a →
      Materialized proto s n h (some a) (.normal (some i),t)

theorem materialize_iff {h : Heap S} (small : n < maxLength) :
    materialize proto s n r h = out ↔ Materialized proto s n h r out := by
  constructor
  · intro eq
    subst out
    cases r with
    | none => exact .absent
    | some a =>
      exact .found rfl (h.allocate_fresh (array proto s n a))
        (h.node_allocate (array proto s n a)) (entries small _ _ _)
  · intro ok
    cases ok with
    | absent => rfl
    | found alloc => rw [materialize,alloc]

end JsProof.Objects.RegExpCore
