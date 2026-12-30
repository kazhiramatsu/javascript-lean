import ObjectIntlDurationRecord

/-!
In the ordinary data projection, each consumed field corresponds to a real Get. Fractional or infinite inputs stop at that field. The absence check, sign check and magnitude bounds happen only after all ten Gets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Digits.Access (Entries literal Walk walk plain)
open Iteration.Proposal (integer integral)

theorem Converted.run {o axes d seen r} (trace : Converted o axes d seen r) :
    convert o axes d seen = some r := by
  induction trace with
  | exhausted last =>
    cases last with
    | missing => rfl
    | invalid bad => rw [convert,finish,bad];rfl
    | accepted good => rw [convert,finish,good];rfl
  | skip missing _ ih => rw [convert,missing,ih];rfl
  | @set k n z _ _ _ _ hit val _ ih =>
    rw [convert,hit]
    dsimp only
    rw [integral.mpr val]
    dsimp only
    rw [ih];rfl
  | @abrupt n k _ _ _ value fail =>
    have absent : integer (.number n) = none := by
      cases eq : integer (.number n) with
      | none => rfl
      | some z => exact False.elim (fail z (integral.mp eq))
    rw [convert,value]
    dsimp only
    rw [absent]

theorem Converted.unique {o axes d seen x y}
    (a : Converted o axes d seen x) (b : Converted o axes d seen y) : x = y :=
  Option.some.inj (a.run.symm.trans b.run)

def Ordered (axes : List Axis) (report : Report) :=
  match report.result with
  | .error (.nonIntegral k) =>
    ∃ earlier later, report.reads = earlier ++ [k] ∧ axes = report.reads ++ later
  | _ => report.reads = axes

theorem earlier {r : Report} {xs} (k : Axis) (ok : Ordered xs r) :
    Ordered (k::xs) (r.before k) := by
  obtain ⟨values,answer⟩ := r
  cases answer with
  | ok => exact congrArg (List.cons k) ok
  | error failed =>
    cases failed with
    | nonIntegral axis =>
      obtain ⟨pre,tail,hoisted,rest⟩ := ok
      exact ⟨k::pre,tail,congrArg (List.cons k) hoisted,congrArg (List.cons k) rest⟩
    | _ => exact congrArg (List.cons k) ok

theorem Converted.ordered {o axes d seen r} (trace : Converted o axes d seen r) :
    Ordered axes r := by
  induction trace with
  | exhausted last => cases last <;> rfl
  | skip _ _ ih | set _ _ _ ih => exact earlier _ ih
  | @abrupt k _ ks _ _ _ _ => exact ⟨[],ks,rfl,rfl⟩

abbrev Store := Heap Unit
def extend (h : Store) (entries : Entries) := (h.allocate (literal entries)).2

structure Reached (h : Store) (entries : Entries) (report : Report) : Prop where
  fresh : h.node h.nodes.length = none
  node : (extend h entries).node h.nodes.length = some (literal entries)
  reads : ∀ call, Walk call (extend h entries) h.nodes.length (literal entries) (report.reads.map Axis.name)
  exactFields : Converted (literal entries) order {} false report
  schedule : Ordered order report

theorem reached {entries r} (ok : evaluate entries = some r) {h : Store}
    (root : h.node 0 = some {}) : Reached h entries r :=
  ⟨Heap.allocate_fresh _ {},Heap.node_allocate _ _,
    fun call => walk call (Heap.allocate_preserves root _) (Heap.node_allocate _ _) (plain _) _,
    converted ok,(converted ok).ordered⟩

theorem Completed.within {d : Record} {seen}
    (done : Completed d seen (.ok d)) :
    d.years.natAbs < 2^32 ∧ d.months.natAbs < 2^32 ∧ d.weeks.natAbs < 2^32 ∧
    d.normalized.natAbs < 1000000000 * 2^53 := by
  cases done with
  | accepted valid => exact Temporal.Duration.within valid

end JsProof.Objects.Intl.Duration
