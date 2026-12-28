import ObjectArrayDenseTrace
import ObjectArraySearch

/-!
A full includes search of a dense data array with no explicit fromIndex.
This specialization uses the original array operations for LengthOfArrayLike,
Get and SameValueZero. It returns at the first matching value, without
consulting a HasProperty result or observing a later element.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArraySearch.Dense
open ArrayCallback.Dense (base buffer Suffix start data)
open ArrayCallback (indexValue)
variable {S : Type} {h : Heap S} {i k : ObjectId} {proto : Option ObjectId}
  {xs ys : List Value} {x : Value}

def request (i : ObjectId) (needle : Value) : Request :=
  ⟨.includes,.object i,needle,none⟩

def query (call : Calls S) (i : ObjectId) (needle : Value) (n : Nat) :=
  requestQuery (base call) (request i needle) i n none

theorem prepared (call : Calls S) (v : Value)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength) :
    prepare (base call) h (request i v) =
      some (.normal (query call i v xs.length),h) := by
  have found := (data call node (key := Assign.lengthKey) (x := indexValue xs.length)
    (w := true) (e := false) (c := false) rfl).2
  have cast : (base call).convert h (indexValue xs.length) =
      some (.normal (truncate (.ofNat xs.length)),h) := rfl
  rw [captured (i := i) (t := h) rfl found cast,length_nat (Nat.le_trans bound (by decide))]
  generalize xs.length = n
  cases n <;> rfl

theorem cell (call : Calls S) (v : Value)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x) :
    (query call i v xs.length).atPosition h k = some (.normal (some x),h) := by
  have size : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact bound
  have own : (buffer proto xs).own (Assign.indexKey k) = some (Descriptor.fresh x) := by
    rw [buffer,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le idx bound),hit];rfl
  change probe (base call) .includes h i (0+k) = _
  rw [Nat.zero_add,includes_get,read,(data call node own).2]
  rfl

def found (v : Value) (xs : List Value) := xs.any (fun a => equal .includes a v)

theorem visits (call : Calls S) (v : Value)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (left : Suffix xs k ys) :
    ∃ pos keys, Visits (query call i v xs.length) h k ⟨.normal pos,h,keys⟩ ∧
      pos.isSome = found v ys ∧ keys.length ≤ ys.length := by
  induction ys generalizing k with
  | nil =>
    have same : k = xs.length := left.1
    exact ⟨none,[],.done (show ¬ k < xs.length by rw [same]; exact Nat.lt_irrefl _),rfl,Nat.le_refl _⟩
  | cons y ys ih =>
    obtain ⟨inside,hit,remaining⟩ := left.next
    have read := cell call v node bound inside hit
    rw [found,List.any_cons]
    cases eq : equal .includes y v with
    | true =>
      refine ⟨some (0+k),[0+k],.stop inside read ?_,rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      change decideStep .includes v (0+k) (.normal (some y)) = _
      rw [decideStep,ite_eq_left eq]
    | false =>
      obtain ⟨pos,keys,rest,res,len⟩ := ih remaining
      refine ⟨pos,(0+k)::keys,.more inside read ?_ rest,res,Nat.succ_le_succ len⟩
      change decideStep .includes v (0+k) (.normal (some y)) = _
      rw [decideStep,eq];rfl

theorem includes (call : Calls S) (v : Value)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength) :
    invoke (base call) h (request i v) xs.length =
      some (.normal (.primitive (.flag (found v xs))),h) := by
  obtain ⟨pos,keys,steps,yes,room⟩ := visits call v node bound (start _)
  have proof : run (base call) h (request i v) xs.length = some ⟨.normal pos,h,keys⟩ :=
    run_iff.mpr ⟨.ready (prepared call v node bound) steps,room⟩
  rw [invoke,proof,← yes];rfl

end JsProof.Objects.ArraySearch.Dense
