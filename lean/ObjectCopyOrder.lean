import ObjectCopyData

/-! Source key order and observable operations for CopyDataProperties.
The target is updated only after a successful Get with the source as
receiver. A throwing getter keeps its side effects and ends the copy. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Copy
open Assign

variable {S : Type} {ops : Ops S} {h h₁ h₂ : Heap S} {i j : ObjectId}
  {k : Key} {source target : Object} {d : Descriptor} {v e : Value}
  {keys : List Key} {call : Calls S}

theorem excluded_iff (excluded : List Key) (key : Key) :
    excluded.any (fun q => decide (key = q)) = true ↔ key ∈ excluded := by
  induction excluded with
  | nil => exact ⟨fun eq => (by cases eq),fun h => by cases h⟩
  | cons x xs ih => rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

theorem retained_iff (excluded all : List Key) (key : Key) :
    key ∈ retaining excluded all ↔ key ∈ all ∧ key ∉ excluded := by
  cases excluded with
  | nil => exact ⟨fun h => ⟨h,fun m => by cases m⟩,And.left⟩
  | cons x xs =>
    rw [retaining,List.mem_filter]
    constructor
    · rintro ⟨m,keep⟩
      exact ⟨m,fun skip => by rw [(excluded_iff _ _).mpr skip] at keep; cases keep⟩
    · rintro ⟨m,fresh⟩
      refine ⟨m,?_⟩
      have absent := Bool.eq_false_iff.mpr (fun h => fresh ((excluded_iff _ _).mp h))
      rw [absent]
      rfl

theorem snapshot (i : ObjectId) (excluded : List Key)
    (scanned : ops.keys h j = some (.normal keys,h₁)) :
    run ops h i (.object j) excluded =
      ((each (copyKey i j) (retaining excluded keys)).run (operations ops) h₁).map
        (Trace.prepend [.keys j (.normal keys)]) := by
  change (copy i j excluded).run (operations ops) h = _
  simp only [copy,Plan.run,Request.invoke,Request.record,operations,scanned]

theorem ordinary_order (node : h.node j = some source) (unique : source.Unique)
    (call : Calls S) (i : ObjectId) (excluded : List Key) :
    run (ordinary call) h i (.object j) excluded =
      ((each (copyKey i j) (retaining excluded source.ownKeys)).run
        (operations (ordinary call)) h).map
        (Trace.prepend [.keys j (.normal source.ownKeys)]) ∧
    source.ownKeys.Nodup ∧
    source.ownKeys.Pairwise (fun a b => a.rank ≤ b.rank) ∧
    (∀ rank, source.ownKeys.filter (fun key => decide (key.rank = rank)) =
      source.creationOrder.filter (fun key => decide (key.rank = rank))) ∧
    ∀ key, key ∈ retaining excluded source.ownKeys ↔
      (source.own key).isSome = true ∧ key ∉ excluded := by
  refine ⟨snapshot i excluded (ordinary_keys node call _),source.ownKeys_unique unique,
    source.ownKeys_sorted,source.ownKeys_stable,?_⟩
  intro key
  rw [retained_iff,source.mem_ownKeys]

theorem hidden (node : h.node j = some source) (found : source.own k = some d)
    (skip : d.enumerable = false) (call : Calls S) (i : ObjectId) :
    (copyKey i j k).run (operations (ordinary call)) h =
      some ⟨.normal (),h,[.own j k (.normal (some d))]⟩ := by
  have own := ordinary_own node call noBox k
  rw [found] at own
  exact skip_key (ops := operations (ordinary call)) i own skip

theorem deleted (node : h.node j = some source) (gone : source.own k = none)
    (call : Calls S) (i : ObjectId) :
    (copyKey i j k).run (operations (ordinary call)) h =
      some ⟨.normal (),h,[.own j k (.normal none)]⟩ := by
  have own := ordinary_own node call noBox k
  rw [gone] at own
  exact skip_key (ops := operations (ordinary call)) i own rfl

theorem getter_throws (node : h.node j = some source) (found : source.own k = some d)
    (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.throwValue e,h₁)) (i : ObjectId) :
    (copyKey i j k).run (operations (ordinary call)) h =
      some ⟨.throwValue e,h₁,[.own j k (.normal (some d)),.read j k (.throwValue e)]⟩ ∧
    ∃ g, call g (.object j) [] h = (.throwValue e,h₁) := by
  have own := ordinary_own node call noBox k
  rw [found] at own
  exact ⟨read_thrown (ops := operations (ordinary call)) i own visible (get_iff.mp read),read.throw_origin⟩

theorem creates_data (node : h.node j = some source) (found : source.own k = some d)
    (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.normal v,h₁))
    (dest : h₁.node i = some target) (ok : canCreate target k = true) :
    (copyKey i j k).run (operations (ordinary call)) h =
      some ⟨.normal (),h₁.setNode i (target.put k (.fresh v)),
        [.own j k (.normal (some d)),.read j k (.normal v),.write i k v (.normal true)]⟩ := by
  have own := ordinary_own node call noBox k
  rw [found] at own
  exact key_write (ops := operations (ordinary call)) own visible (get_iff.mp read)
    (allowed dest ok v)

theorem create_refused (node : h.node j = some source) (found : source.own k = some d)
    (visible : d.enumerable = true)
    (read : Get call h j k (.object j) h.nodes.length (.normal v,h₁))
    (dest : h₁.node i = some target) (bad : canCreate target k = false) :
    (copyKey i j k).run (operations (ordinary call)) h =
      some ⟨.typeError,h₁,[.own j k (.normal (some d)),.read j k (.normal v),
        .write i k v (.normal false)]⟩ := by
  have own := ordinary_own node call noBox k
  rw [found] at own
  exact key_write (ops := operations (ordinary call)) own visible (get_iff.mp read)
    (refused dest bad v)

theorem partial_commit {front back : List Key} {prior observed : List Event}
    {failure : Completion Unit}
    (before : (each (copyKey i j) front).run (operations ops) h = some ⟨.normal (),h₁,prior⟩)
    (stop : (copyKey i j k).run (operations ops) h₁ = some ⟨failure,h₂,observed⟩)
    (abrupt : failure ≠ .normal ()) :
    (each (copyKey i j) (front ++ k :: back)).run (operations ops) h =
      some ⟨failure,h₂,prior ++ observed⟩ := key_stop before stop abrupt

end JsProof.Objects.Copy
