import JModelArraySearchTrace
import Test262ArrayHost
import Test262ArrayNeedle

/-!
Lookup of the method and evaluation of the needle precede the search.
Preserve the intermediate receiver heap and the observation selected by
each assertion, including division by the returned positive zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchInputs
open Test262 SearchWalk
open IteratorCells (Memory)
open IteratorCells.Id (source)
open GeneratorMeta (key)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode helper : Bool} {src : String}
  {h z : Memory}

namespace Hosted
open Test262.ArrayHost

def Look (host : Host) (h : Memory) (q : ArrayHost.Query) (z : Memory) :=
  resolved h host q.method = true ∧
  ∃ v value, q.needle.read h = some v ∧
    (∀ i, q.needle = .member i →
      Objects.Get IteratorCells.invoke h source (Objects.Assign.indexKey i) (.object source)
        h.nodes.length (.normal v,h)) ∧
    Sparse ops h (request host q v) value z ∧ (!z.extra.bad && q.matches value) = true

theorem look_iff {host q} : Look host h q z ↔ Searched host q h z := by
  constructor
  · rintro ⟨found,v,x,read,_,hit,check⟩
    obtain ⟨fast,normal⟩ := (sparse_iff plain_ops).mp hit
    exact ⟨found,v,x,read,fast,normal,check⟩
  · rintro ⟨found,v,x,read,fast,normal,check⟩
    refine ⟨found,v,x,read,?_,(sparse_iff plain_ops).mpr ⟨fast,normal⟩,check⟩
    intro i member
    rw [member] at read
    exact member_before_search read

theorem steps {host xs} : Sequence host h xs z ↔ Series.Path (Look host) h xs z := by
  refine Series.by_steps ?_ ?_
  · intros; constructor
    · intro empty; cases empty; rfl
    · rintro rfl; exact .done
  · intros; constructor
    · intro step
      cases step with
      | more hit tail => exact ⟨_,look_iff.mpr hit,tail⟩
    · exact fun ⟨_,hit,tail⟩ => .more (look_iff.mp hit) tail

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ z h,
      setup p.host = some h ∧ Series.Path (Look p.host) h p.queries z) :=
  Series.file fun _ => and_congr_right fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => steps

end Hosted

namespace Identity
open Test262.ArrayNeedle
open ArrayHost (methodName methodRef ops plain_ops)
variable {l : Locals} {q : ArrayNeedle.Check}

def Look (l : Locals) (h : Memory) (q : ArrayNeedle.Check) (z : Memory) :=
  available h q = true ∧
  Objects.Get IteratorCells.invoke h source (key (methodName q.method)) (.object source)
    h.nodes.length (.normal (.object (methodRef q.method)),h) ∧
  ∃ v a answer seen, resolve l h q.needle = some (v,a) ∧ Sparse ops a (q.request v) answer z ∧
    q.observe answer = some seen ∧ (!z.extra.bad && Properties.same seen (.primitive q.expected)) = true ∧
    (q.method ≠ .includes → q.divisorOf = some (.ofNat 1) →
      answer = Objects.ArraySearch.answer q.method (some 0) →
      seen = .primitive (.number .posInfinity))

theorem look_iff : Look l h q z ↔ Acted l q h z := by
  constructor
  · rintro ⟨found,_,v,a,x,y,read,hit,seen,check,_⟩
    obtain ⟨fast,normal⟩ := (sparse_iff plain_ops).mp hit
    exact ⟨found,v,a,x,y,read,fast,normal,seen,check⟩
  · intro ok
    have get := (first_or_miss ok).1
    obtain ⟨found,v,a,x,y,read,fast,normal,seen,check⟩ := ok
    refine ⟨found,get,v,a,x,y,read,(sparse_iff plain_ops).mpr ⟨fast,normal⟩,seen,check,?_⟩
    intro method divided atZero
    rw [atZero] at seen
    exact Option.some.inj (seen.symm.trans (positive_zero method divided))

theorem steps {xs} : Sequence l h xs z ↔ Series.Path (Look l) h xs z := by
  refine Series.by_steps ?_ ?_
  · intros; constructor
    · intro empty; cases empty; rfl
    · rintro rfl; exact .done
  · intros; constructor
    · intro step
      cases step with
      | more hit tail => exact ⟨_,look_iff.mpr hit,tail⟩
    · exact fun ⟨_,hit,tail⟩ => .more (look_iff.mp hit) tail

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ z l h,
      Initialized p.setup l h ∧ Series.Path (Look l) h p.checks z) :=
  Series.file fun _ => and_congr_right fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => steps

end Identity
end JsProof.JSCert.Registered.SearchInputs
