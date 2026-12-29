import ObjectTypedOrder
import ObjectArraySortDecorate

/-!
SortIndexedProperties with read-through-holes on a collected typed array.
Each occurrence retains its original index. The stable specification is
independent of the particular implementation-defined comparison schedule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Order
open Values

open ArraySort (Keyer SortKey Entry Ordered Stable decorate sorted sorted_iff)

def key : Bool → Keyer
  | false,.primitive (.number n) => some (.numeric (ordinal n))
  | true,.primitive (.big i) => some (.numeric i)
  | _,_ => none

theorem number_order (x y : Number) :
    ArraySort.le (.numeric (ordinal x)) (.numeric (ordinal y)) = true ↔ ¬Less y x := by
  change decide (ordinal x ≤ ordinal y) = true ↔ _
  rw [decide_eq_true_eq,← ordinal_lt,Int.not_lt]

theorem bigint_order (x y : Int) :
    ArraySort.le (.numeric x) (.numeric y) = true ↔ x ≤ y :=
  ⟨of_decide_eq_true,decide_eq_true⟩

def payload : List Value → Option (List Datum)
  | [] => some []
  | .primitive x::vs => return x :: (← payload vs)
  | _ => none

def order (k : Keyer) (xs : List Datum) : Option (List Datum) := do
  let sortedValues ← sorted k (xs.map Value.primitive)
  payload sortedValues

def InOrder (k : Keyer) (xs ys : List Datum) :=
  Ordered k (xs.map Value.primitive) (ys.map Value.primitive)

variable {vs : List Value} {xs ys zs : List Datum} {k : Keyer}

theorem payload_roundtrip (xs : List Datum) : payload (xs.map Value.primitive) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,payload,ih];rfl

theorem payload_iff : payload vs = some ys ↔ vs = ys.map Value.primitive := by
  refine ⟨fun result => ?_,fun eq => eq ▸ payload_roundtrip ys⟩
  induction vs generalizing ys with
  | nil => cases result;rfl
  | cons x vs ih =>
    cases x with
    | object | symbol => cases result
    | primitive x =>
      obtain ⟨us,tail,done⟩ := Assign.bind_some_iff.mp result
      cases done
      exact congrArg (List.cons (.primitive x)) (ih tail)

theorem order_iff : order k xs = some ys ↔ InOrder k xs ys := by
  constructor
  · intro ok
    obtain ⟨zs,done,back⟩ := Assign.bind_some_iff.mp ok
    rw [payload_iff.mp back] at done
    exact sorted_iff.mp done
  · intro ok
    rw [order,sorted_iff.mpr ok]; exact payload_roundtrip _

theorem InOrder.unique (left : InOrder k xs ys) (right : InOrder k xs zs) : ys = zs :=
  Option.some.inj ((order_iff.mpr left).symm.trans (order_iff.mpr right))

theorem InOrder.length (ok : InOrder k xs ys) : ys.length = xs.length := by
  have len := Ordered.length ok
  rw [List.length_map,List.length_map] at len
  exact len

theorem InOrder.stable (ok : InOrder k xs ys) :
    ∃ input output : List Entry, decorate k 0 (xs.map Value.primitive) = some input ∧
      input.Pairwise ArraySort.Earlier ∧ output.Perm input ∧ output.Pairwise ArraySort.Before ∧
      output.map Entry.value = ys.map Value.primitive := by
  obtain ⟨ts,us,d,stable,eq⟩ := ok
  exact ⟨ts,us,d,(ArraySort.decorated d).2.1,stable.1,stable.2,eq⟩

def Eligible (k : Keyer) (xs : List Datum) :=
  ∀ x ∈ xs, ∃ rank, k (.primitive x) = some rank

theorem stamped (ok : Eligible k xs) (i : Nat) :
    ∃ ts, decorate k i (xs.map Value.primitive) = some ts := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨rank,eq⟩ := ok x (.head _)
    obtain ⟨ts,d⟩ := ih (fun v mem => ok v (.tail _ mem)) (i+1)
    refine ⟨⟨rank,i,.primitive x⟩::ts,?_⟩
    rw [List.map_cons,decorate,eq]
    change (do let rest ← decorate k (i+1) _; pure (_::rest)) = _
    rw [d];rfl

theorem mapped {v : Value} (hit : v ∈ xs.map Value.primitive) : ∃ x, v = .primitive x := by
  induction xs with
  | nil => cases hit
  | cons _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | tail
    · exact ⟨_,rfl⟩
    · exact ih tail

theorem unpack (valid : ∀ v ∈ vs, ∃ x, v = .primitive x) : ∃ ys : List Datum, vs = ys.map Value.primitive := by
  induction vs with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    obtain ⟨x,rfl⟩ := valid v (.head _)
    obtain ⟨ys,ok⟩ := ih (fun a h => valid a (.tail _ h))
    exact ⟨x::ys,congrArg (List.cons _) ok⟩

theorem total (valid : Eligible k xs) :
    ∃ ys, order k xs = some ys ∧ ∀ zs, InOrder k xs zs → ys = zs := by
  obtain ⟨ts,d⟩ := stamped valid 0
  have run := ArraySort.ordered (ArraySort.decorated d).2.1
  have us : Ordered k (xs.map Value.primitive) ((ArraySort.order ts).map Entry.value) :=
    ⟨_,_,d,run,rfl⟩
  obtain ⟨ys,eq⟩ := unpack (vs:=(ArraySort.order ts).map Entry.value) (fun _ member => mapped (xs:=xs) (us.perm.mem_iff.mp member))
  rw [eq] at us
  exact ⟨ys,order_iff.mpr us,fun _ other => InOrder.unique us other⟩

theorem numbers (xs : List Number) : Eligible (key false) (xs.map Datum.number) := by
  intro x mem
  induction xs with
  | nil => cases mem
  | cons n ns ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,rfl⟩
    · exact ih tail

theorem bigints (xs : List Int) : Eligible (key true) (xs.map Datum.big) := by
  intro x mem
  induction xs with
  | nil => cases mem
  | cons n ns ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,rfl⟩
    · exact ih tail

end JsProof.Objects.TypedArrays.Order
