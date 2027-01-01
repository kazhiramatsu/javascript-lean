import FlowPropertiesIssue
import FlowSeries

/-! Adjacent invocations share a heap. This also makes a stale request
    unexecutable after deletion, even with intervening probes. Source
    files still use the original one-statement grammar. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

variable {q : Invocation} {xs ys : List Invocation} {table : Table}

def compile (xs : List Invocation) : Code S :=
  Flow.Series.compile Flow.Plan.send xs

def Evaluates (call : Calls S) (table : Table) (h : Heap S)
    (xs : List Invocation) (t : Heap S) : Prop :=
  Flow.VM.Trace (expand call table)
    (Flow.VM.start (compile xs) h) (Flow.VM.start (.done ()) t)

theorem empty_iff : Evaluates call table h [] t ↔ h = t :=
  Flow.VM.execution_iff.trans Flow.Series.empty

theorem cons_iff : Evaluates call table h (q :: xs) t ↔
    ∃ u, Issued call table h q u ∧ Evaluates call table u xs t := by
  rw [Evaluates,Flow.VM.execution_iff,compile,Flow.Series.cons]
  constructor
  · rintro ⟨_,first,rest⟩
    exact ⟨_,send_iff.mp first,Flow.VM.execution_iff.mpr rest⟩
  · rintro ⟨_,first,rest⟩
    exact ⟨_,send_iff.mpr first,Flow.VM.execution_iff.mp rest⟩

theorem single_iff : Evaluates call table h [q] t ↔ Issued call table h q t := by
  rw [cons_iff]
  constructor
  · rintro ⟨_,first,rest⟩
    cases empty_iff.mp rest
    exact first
  · exact fun first => ⟨_,first,empty_iff.mpr rfl⟩

theorem append_iff : Evaluates call table h (xs ++ ys) t ↔
    ∃ u, Evaluates call table h xs u ∧ Evaluates call table u ys t :=
  Flow.Series.trace_append

theorem unique {other : Calls S} (first : Evaluates call table h xs t)
    (second : Evaluates other table h xs u) : t = u := by
  induction xs generalizing h with
  | nil => exact (empty_iff.mp first).symm.trans (empty_iff.mp second)
  | cons q xs ih =>
    obtain ⟨_,a,tail⟩ := cons_iff.mp first
    obtain ⟨_,b,rest⟩ := cons_iff.mp second
    cases a.unique b
    exact ih tail rest

theorem preserves_extra (run : Evaluates call table h xs t) : t.extra = h.extra := by
  induction xs generalizing h with
  | nil => cases empty_iff.mp run; rfl
  | cons q xs ih =>
    obtain ⟨_,first,rest⟩ := cons_iff.mp run
    have same := ih rest
    obtain ⟨_,_,_,rfl⟩ := first.frame
    exact same

def ownAt (h : Heap S) (i : ObjectId) (k : Key) :=
  (h.node i).bind (fun obj => obj.own k)

theorem Issued.removed (run : Issued call table h q t) :
    ownAt t q.holder q.statement.key = none := by
  obtain ⟨_,node,_,rfl⟩ := run.frame
  rw [ownAt,Heap.node_setNode node,Option.bind_some,Object.own_erase]

theorem Issued.kept (run : Issued call table h q t)
    (other : i ≠ q.holder ∨ k ≠ q.statement.key) :
    ownAt t i k = ownAt h i k := by
  obtain ⟨_,node,_,rfl⟩ := run.frame
  by_cases eq : i = q.holder
  · cases eq
    have ne := other.resolve_left (fun bad => bad rfl)
    rw [ownAt,ownAt,Heap.node_setNode node,node,Option.bind_some,Option.bind_some,
      Object.own_erase_other _ ne]
  · rw [ownAt,ownAt,Heap.node_setNode_other h eq]

theorem stays_absent (run : Evaluates call table h xs t) (gone : ownAt h i k = none) :
    ownAt t i k = none := by
  induction xs generalizing h with
  | nil => cases empty_iff.mp run; exact gone
  | cons q xs ih =>
    obtain ⟨_,first,rest⟩ := cons_iff.mp run
    apply ih rest
    by_cases holder : i = q.holder
    · by_cases key : k = q.statement.key
      · rw [holder,key]
        exact first.removed
      · exact (first.kept (.inr key)).trans gone
    · exact (first.kept (.inl holder)).trans gone

theorem stale {r : Invocation} (sameHolder : q.holder = r.holder)
    (sameKey : q.statement.key = r.statement.key) :
    ¬ Evaluates call table h (q :: (xs ++ r :: ys)) t := by
  intro run
  obtain ⟨_,first,rest⟩ := cons_iff.mp run
  obtain ⟨_,mid,tail⟩ := append_iff.mp rest
  obtain ⟨_,later,_⟩ := cons_iff.mp tail
  have gone := stays_absent mid first.removed
  obtain ⟨_,node,live,_⟩ := later.frame
  rw [ownAt,sameHolder,sameKey,node,Option.bind_some] at gone
  rw [gone] at live
  cases live

theorem unknown (absent : Properties.lookup table q.statement = none) :
    ¬ Evaluates call table h (q :: xs) t := by
  intro run
  obtain ⟨_,⟨_,site,_⟩,_⟩ := cons_iff.mp run
  rw [absent] at site
  cases site

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.empty_iff
#print axioms JsProof.Test262.PropertyComposition.cons_iff
#print axioms JsProof.Test262.PropertyComposition.single_iff
#print axioms JsProof.Test262.PropertyComposition.append_iff
#print axioms JsProof.Test262.PropertyComposition.unique
#print axioms JsProof.Test262.PropertyComposition.preserves_extra
#print axioms JsProof.Test262.PropertyComposition.Issued.removed
#print axioms JsProof.Test262.PropertyComposition.Issued.kept
#print axioms JsProof.Test262.PropertyComposition.stays_absent
#print axioms JsProof.Test262.PropertyComposition.stale
#print axioms JsProof.Test262.PropertyComposition.unknown
