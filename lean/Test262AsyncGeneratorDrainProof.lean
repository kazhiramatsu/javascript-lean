import Test262AsyncGeneratorDrainModel

/-!
Correctness of the two-list implementation. A scan consumes its
entire input or stops with the awaiting head and suffix intact.
Combining two scans produces exactly one maximal drain derivation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Record ended)

theorem Drain.append {xs out tail ys more rest} (h : Drain xs out tail) (empty : tail = [])
    (k : Drain ys more rest) : Drain (xs ++ ys) (out ++ more) rest := by
  induction h with
  | done => exact k
  | pause => cases empty
  | next _ ih => exact .next (ih empty)
  | raise _ ih => exact .raise (ih empty)

theorem Drain.parked {xs out tail hd rest} (h : Drain xs out tail) (eq : tail = hd :: rest)
    (ys : List Request) : Drain (xs ++ ys) out (hd :: (rest ++ ys)) := by
  induction h with
  | done => cases eq
  | pause => cases eq; exact .pause
  | next _ ih => exact .next (ih eq)
  | raise _ ih => exact .raise (ih eq)

inductive Scan (xs rear : List Request) (out : List Record) : Queue → Prop
  | empty : Drain xs out [] → Scan xs rear out .idle
  | waiting {i v front} : Drain xs out (.leave i v :: front) →
      Scan xs rear out (.waiting i v front rear)

theorem scan {xs rear acc q rs} (h : flush rear acc xs = (q,rs)) :
    ∃ out, rs = out.reverse ++ acc ∧ Scan xs rear out q := by
  induction xs generalizing acc with
  | nil => cases h; exact ⟨[],rfl,.empty .done⟩
  | cons x xs ih =>
    cases x with
    | leave => cases h; exact ⟨[],rfl,.waiting .pause⟩
    | next i v =>
      rw [flush] at h
      obtain ⟨out,eq,step⟩ := ih h
      refine ⟨(i,ended) :: out,?_,?_⟩
      · rw [List.reverse_cons,List.append_assoc]; exact eq
      · cases step with
        | empty k => exact .empty (.next k)
        | waiting k => exact .waiting (.next k)
    | raise i e =>
      rw [flush] at h
      obtain ⟨out,eq,step⟩ := ih h
      refine ⟨(i,.reject e) :: out,?_,?_⟩
      · rw [List.reverse_cons,List.append_assoc]; exact eq
      · cases step with
        | empty k => exact .empty (.raise k)
        | waiting k => exact .waiting (.raise k)

theorem Scan.last {xs out q} (h : Scan xs [] out q) : Drain xs out q.contents := by
  cases h with
  | empty k => exact k
  | waiting k => rw [Queue.contents,List.reverse_nil,List.append_nil]; exact k

theorem view {α β : Type} (pair : α × β) : ∃ x y, pair = (x,y) := ⟨pair.1,pair.2,rfl⟩

theorem drained {front rear acc q rs} (run : drain front rear acc = (q,rs)) :
    ∃ out, rs = acc.reverse ++ out ∧ Drain (front ++ rear.reverse) out q.contents := by
  rw [drain] at run
  obtain ⟨first,a,h⟩ := view (flush rear acc front)
  rw [h] at run
  obtain ⟨out,eq,step⟩ := scan h
  cases step with
  | waiting k =>
    cases run
    refine ⟨out,?_,k.parked rfl _⟩
    rw [eq,List.reverse_append,List.reverse_reverse]
  | empty k =>
    obtain ⟨next,b,g⟩ := view (flush [] a rear.reverse)
    dsimp only at run
    rw [g] at run
    cases run
    obtain ⟨more,tail,step⟩ := scan g
    refine ⟨out ++ more,?_,k.append rfl step.last⟩
    rw [tail,eq,List.reverse_append,List.reverse_reverse,List.reverse_append,List.reverse_reverse,
      List.append_assoc]

end JsProof.Test262.AsyncGeneratorDrain
