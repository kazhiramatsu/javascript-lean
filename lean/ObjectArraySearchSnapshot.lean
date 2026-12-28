import ObjectArraySearch

/-!
A preparation may change state. After it ends, if reading each key
is pure on the chosen heap, every visited position uses that very heap.
This needs no purity assumption at other heaps and no assumption about
the behavior of the argument conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch
open Values

variable {S : Type} {k : Nat} {q : Query S} {h : Heap S} {p : Nat} {z : Trail S}
  {read : Nat → Option Value}

def Snapshot (q : Query S) (h : Heap S) (read : Nat → Option Value) :=
  ∀ j, j < q.window.count → q.atPosition h j = some (.normal (read (q.window.index j)),h)

theorem Visits.unchanged (run : Visits q h p z) (stable : Snapshot q h read) : z.heap = h := by
  induction run with
  | done => rfl
  | stop active got _ =>
    rw [stable _ active] at got
    cases got
    rfl
  | more active got _ _ ih =>
    rw [stable _ active] at got
    cases got
    exact ih stable

theorem Prefix.unchanged {t : Heap S} {n : Nat}
    (run : Prefix q h p t n) (stable : Snapshot q h read) : t = h := by
  induction run with
  | empty => rfl
  | more active got _ _ ih =>
    rw [stable _ active] at got
    cases got
    exact ih stable

theorem Visits.snapshot_hit (run : Visits q h 0 z) (stable : Snapshot q h read)
    (hit : z.result = .normal (some k)) :
    ∃ j v, Prefix q h 0 h j ∧ j < q.window.count ∧ k = q.window.index j ∧
      k < q.window.length ∧ read k = some v ∧ equal q.method v q.needle = true := by
  obtain ⟨_,_,v,prior,active,rfl,inside,found,same⟩ := run.first hit
  rw [prior.unchanged stable,stable _ active] at found
  exact ⟨_,v,prior.unchanged stable ▸ prior,active,rfl,inside,
    Completion.normal.inj (congrArg Prod.fst (Option.some.inj found)),same⟩

theorem Visits.snapshot_miss (run : Visits q h 0 z) (stable : Snapshot q h read)
    (miss : z.result = .normal none) : Prefix q h 0 h q.window.count := by
  have allDone := run.miss miss
  rw [run.unchanged stable] at allDone
  exact allDone

end JsProof.Objects.ArraySearch
