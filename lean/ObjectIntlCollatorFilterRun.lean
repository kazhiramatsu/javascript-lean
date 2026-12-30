import ObjectIntlCollatorFilterTable
import ValueDomain

/-!
Run all four filters on the same source in the order of its table of
expectations. Allocating the next result preserves every prior object,
including the source. Locale-sensitive equality is an explicit finite
assumption, not a universal claim about accented letters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorFilter
open Values (Text checked_all)
open CollatorData (values)
open ArrayCallback.Dense (buffer)
open ArrayCallback.DenseFilter (Filtered execute)

structure Query where
  target : Text
  xs : List Text
  expected : Table
  deriving Repr, Lean.ToExpr

def checkRow (q : Query) (k : Level) :=
  decide ((q.expected.get k).length ≤ Arrays.maxLength) &&
  decide (q.xs.filter (choose k q.target) = q.expected.get k)

def verify (q : Query) :=
  Strings.allowed q.target && decide (0 < q.xs.length) &&
  decide (q.xs.length ≤ Arrays.maxLength) && q.xs.all Strings.allowed &&
  levels.all (checkRow q)

abbrev Engine := Level → CollatorSort.Order
def Matches (q : Query) (f : Engine) :=
  ∀ k, Supports (f k) k q.target q.xs

structure Source (q : Query) : Prop where
  target : Strings.allowed q.target = true
  nonempty : 0 < q.xs.length
  bounded : (values q.xs).length ≤ Arrays.maxLength
  texts : ∀ x ∈ q.xs, Strings.allowed x = true
  rows : ∀ k, Fetched q.expected k ∧ q.xs.filter (choose k q.target) = q.expected.get k

theorem source {q} (ok : verify q = true) : Source q := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,checked_all,checked_all] at ok
  obtain ⟨⟨⟨⟨target,enough⟩,size⟩,inputs⟩,rows⟩ := ok
  refine ⟨target,enough,?_,inputs,?_⟩
  · rw [values,List.length_map];exact size
  · intro k
    have member : k ∈ levels := by cases k <;> decide
    have eq := rows k member
    rw [checkRow,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at eq
    exact ⟨fetched eq.1,eq.2⟩

def CallsIn (q : Query) (f : Engine) (k : Level) :=
  ∀ x ∈ q.xs, ∀ (ops : Strings.Ops Unit) h self,
    CollatorSort.invoke ops h (f k) self (Compare.text x) (Compare.text q.target) =
      some (.normal ((f k).compare x q.target),h)

inductive Runs (q : Query) (f : Engine) (call : Calls Unit) (i : Nat)
    (callbackId : Level → ObjectId) (proto : Option ObjectId) :
    List Level → Heap Unit → Heap Unit → Prop where
  | done : Runs q f call i callbackId proto [] h h
  | step : CallsIn q f k →
    Filtered call h u i (callbackId k) (callback (f k) q.target) proto (values q.xs)
      (values (q.expected.get k)) → Fetched q.expected k →
    Runs q f call i callbackId proto ks u t → Runs q f call i callbackId proto (k::ks) h t

theorem run {q : Query} {f : Engine} (valid : Source q) (data : Matches q f)
    (call : Calls Unit) (callbackId) (ks) {h : Heap Unit} {i p}
    (input : h.node i = some (buffer p (values q.xs))) :
    ∃ t, Runs q f call i callbackId p ks h t := by
  induction ks generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons k ks ih =>
    have calls : CallsIn q f k :=
      fun x m ops state self => callbackResult (f k) _ _ (valid.texts x m) valid.target ops state self
    obtain ⟨u,ok⟩ := execute call (callbackId k) (callback (f k) q.target) input valid.bounded
    rw [selected (data k),(valid.rows k).2] at ok
    obtain ⟨t,rest⟩ := ih (ok.original.2 _ _ input)
    exact ⟨t,.step calls ok (valid.rows k).1 rest⟩

structure Checked (q : Query) : Prop where
  data : Source q
  names : Enumerated q.expected
  bound : CollatorSort.Cached
  sequence : ∀ f, Matches q f → ∀ call ids h i p,
    Heap.node (S:=Unit) h i = some (buffer p (values q.xs)) →
      ∃ t, Runs q f call i ids p levels h t

theorem verified {q} (ok : verify q = true) : Checked q :=
  ⟨source ok,enumerated _,CollatorSort.cached,
    fun _ data call ids _ _ _ node => run (source ok) data call ids levels node⟩

end JsProof.Objects.Intl.CollatorFilter
