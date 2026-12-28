import ObjectArrayDenseForEach

/-! Full forEach trace from a finite successful pure predicate check.
Every event contains the actual value, ascending index and same
array receiver. There is no callback for an out-of-range position. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayCallback.Dense
variable {S : Type} {h : Heap S} {i fn k : ObjectId} {p : Value → Bool}
  {proto : Option ObjectId} {xs ys : List Value}

def Suffix (xs : List Value) (k : Nat) (ys : List Value) :=
  k + ys.length = xs.length ∧
  ∀ j, Arrays.slot (xs.map some) (k+j) = Arrays.slot (ys.map some) j

theorem start (xs : List Value) : Suffix xs 0 xs := by
  refine ⟨Nat.zero_add _,?_⟩
  intro j;rw [Nat.zero_add]

theorem Suffix.next (ok : Suffix xs k (y :: ys)) :
    k < xs.length ∧ Arrays.slot (xs.map some) k = some y ∧ Suffix xs (k+1) ys := by
  obtain ⟨len,slots⟩ := ok
  rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at len
  refine ⟨len ▸ Nat.le_add_right _ _,slots 0,len,?_⟩
  intro j
  rw [Nat.succ_add,← Nat.add_succ,slots]
  rfl

theorem visits (call : Calls S) (fn : ObjectId)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (left : Suffix xs k ys) (all : ys.all p = true) :
    Visits (loop call i fn p xs.length) h {} k ⟨.normal .undef,h,events i fn k ys⟩ := by
  induction ys generalizing k with
  | nil =>
    have same : k = xs.length := left.1
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq same.symm))
  | cons y ys ih =>
    obtain ⟨inside,hit,remaining⟩ := left.next
    rw [List.all_cons] at all
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp all
    exact .more inside (tick call fn node bound inside hit yes) rfl (ih remaining rest)

theorem executes (call : Calls S) (fn : ObjectId)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (all : xs.all p = true) :
    Executes (ops call fn p) h (request i fn) ⟨.normal .undef,h,events i fn 0 xs⟩ :=
  .ready (prepared call fn p node bound) (visits call fn node bound (start _) all)

theorem count (i fn k : Nat) (xs : List Value) : (events i fn k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => rw [events,List.length_cons,ih,List.length_cons]

theorem enough (call : Calls S) (fn : ObjectId)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (all : xs.all p = true) :
    run (ops call fn p) h (request i fn) xs.length =
      some ⟨.normal .undef,h,events i fn 0 xs⟩ :=
  run_iff.mpr ⟨executes call fn node bound all,Nat.le_of_eq (count ..)⟩

end JsProof.Objects.ArrayCallback.Dense
