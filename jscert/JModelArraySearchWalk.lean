import JModelArrayMethods
import JModelSeries
import FlowClassSearchRun
import ObjectArraySearchOutcome

/-!
A search prefix fixes successive positions in the captured window.
A proposed heap transition for a missed position must be justified by
a VM probe and a failed comparison or a hole. The last slot or the
exhausted window is separate. Keep the exact key sequence, even when
the array object or its length changed between two probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SearchWalk
open Flow Objects.ArraySearch
variable {S : Type} {q : Query S} {h u t : Objects.Heap S} {p n : Nat}
  {v : Objects.Completion (Option Objects.Value)} {tr : Trail S}

def Read (q : Query S) (h : Objects.Heap S) (p : Nat)
    (v : Objects.Completion (Option Objects.Value)) (t : Objects.Heap S) : Prop :=
  VM.Trace Linear.expansion
    (VM.start (IndexSearch.probe (ArrayMethods.search q.ops) q.method q.receiver (q.window.index p)) h)
    (VM.start (.done v) t)

theorem read_iff : Read q h p v t ↔ q.atPosition h p = some (v,t) :=
  Effect.Implements.trace (IndexSearch.probe_iff (ArrayMethods.search_ok _) _ _ _)

def Miss (q : Query S) (h : Objects.Heap S) (p : Nat) (t : Objects.Heap S) :=
  p < q.window.count ∧ ∃ v, Read q h p v t ∧ q.stop p v = none

def positions (p : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => p :: positions (p+1) k

def End (q : Query S) (u : Objects.Heap S) (p : Nat)
    (result : Objects.Completion (Option Nat)) (t : Objects.Heap S) (tail : List Nat) :=
  (¬ p < q.window.count) ∧ result = .normal none ∧ u = t ∧ tail = [] ∨
  p < q.window.count ∧ ∃ v, Read q u p v t ∧ q.stop p v = some result ∧ tail = [q.window.index p]

def Journey (q : Query S) (h : Objects.Heap S) (p : Nat) (tr : Trail S) :=
  ∃ n u tail, Series.Path (Miss q) h (positions p n) u ∧
    End q u (p+n) tr.result tr.heap tail ∧
    tr.keys = (positions p n).map q.window.index ++ tail

theorem extend (run : Visits q h p tr) : Journey q h p tr := by
  induction run with
  | done reached =>
    exact ⟨0,_,[],Series.empty.mpr rfl,.inl ⟨reached,rfl,rfl,rfl⟩,rfl⟩
  | stop valid hit last =>
    exact ⟨0,_,_,Series.empty.mpr rfl,.inr ⟨valid,_,read_iff.mpr hit,last,rfl⟩,rfl⟩
  | more valid hit skip _ ih =>
    obtain ⟨n,u,tail,earlier,final,keys⟩ := ih
    refine ⟨n+1,u,tail,Series.cons.mpr ⟨_,⟨valid,_,read_iff.mpr hit,skip⟩,earlier⟩,?_,?_⟩
    · rw [Nat.add_succ,← Nat.succ_add]
      exact final
    · exact congrArg (List.cons _) keys

theorem recover {tail : List Nat} {v : Objects.Completion (Option Nat)}
    (prior : Series.Path (Miss q) h (positions p n) u) (stop : End q u (p+n) v t tail) :
    Visits q h p ⟨v,t,(positions p n).map q.window.index ++ tail⟩ := by
  induction n generalizing p h with
  | zero =>
    cases Series.empty.mp prior
    rcases stop with ⟨past,rfl,rfl,rfl⟩ | ⟨inside,_,read,finish,rfl⟩
    · exact .done past
    · exact .stop inside (read_iff.mp read) finish
  | succ n ih =>
    obtain ⟨live,⟨inside,_,hit,skip⟩,later⟩ := Series.cons.mp prior
    rw [Nat.add_succ,← Nat.succ_add] at stop
    exact .more inside (read_iff.mp hit) skip (ih later stop)

theorem journey_iff : Journey q h p tr ↔ Visits q h p tr := by
  constructor
  · obtain ⟨v,t,xs⟩ := tr
    rintro ⟨n,u,tail,path,stop,order⟩
    change xs = _ at order
    subst xs
    exact recover path stop
  · exact extend

theorem prefix_iff {endPos : Nat} :
    Prefix q h p t endPos ↔
      ∃ k, p+k = endPos ∧ Series.Path (Miss q) h (positions p k) t := by
  constructor
  · intro hit
    induction hit with
    | empty => exact ⟨0,rfl,Series.empty.mpr rfl⟩
    | more inside probe absent _ ih =>
      obtain ⟨k,last,path⟩ := ih
      refine ⟨k+1,?_,Series.cons.mpr ⟨_,⟨inside,_,read_iff.mpr probe,skipped_iff.mpr absent⟩,path⟩⟩
      rw [Nat.add_succ,← Nat.succ_add]
      exact last
  · rintro ⟨k,rfl,path⟩
    induction k generalizing p h with
    | zero =>
      cases Series.empty.mp path
      exact .empty
    | succ k ih =>
      obtain ⟨u,⟨inside,_,read,miss⟩,later⟩ := Series.cons.mp path
      rw [Nat.add_succ,← Nat.succ_add]
      exact .more inside (read_iff.mp read) (skipped_iff.mp miss) (ih later)

end JsProof.JSCert.Registered.SearchWalk
