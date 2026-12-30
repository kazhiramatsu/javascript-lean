import Test262TemporalLunarPairCalls

/-!
At each iteration the heap still contains the dense array and its
remaining records. Termination requires the iterator index to reach
the original length. The admissible host class is inhabited.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl

variable {S : Type} {w t : World S} {r : Host} {p : Params}
  {x : Row} {o : Overflow} {a b : DateValue} {i j : ObjectId}
variable {q : Program} {xs : List Row} {n : Nat}

inductive Visits (strict : Bool) (r : Host) (l : Layout) (j : ObjectId) :
    World S → List Row → ObjectId → Nat → World S → Prop where
  | done {w : World S} {i n : Nat} :
    Stream w.heap j i n 0 → Visits strict r l j w [] i n w
  | next {w u t : World S} {x : Row} {xs : List Row} {i n : Nat} :
    TagOrder.Read w.heap j n (.object i) → Body strict r l x i w u →
    Visits strict r l j u xs (i+1) (n+1) t → Visits strict r l j w (x::xs) i n t

theorem visit {l : Layout} (strict : Bool) (live : Live r l.params w)
    (table : Present r w.heap xs i) (stream : Stream w.heap j i n xs.length)
    (ok : xs.all (checkRow l)) :
    ∃ t, Visits strict r l j w xs i n t ∧ w.extendsHeap t := by
  induction xs generalizing w i n with
  | nil => exact ⟨w,.done stream,World.unchanged w⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases table with
    | more head rest =>
      obtain ⟨hit,more⟩ := Stream.next stream
      obtain ⟨u,step,kept⟩ := runBody strict live head ok.1
      have holds : TemporalLunarDelta.Preserves w.heap u.heap :=
        fun j o node => (kept.2 j o node).1
      obtain ⟨t,tail,pres⟩ := ih (live.keep kept) (rest.keep holds) (more.keep holds) ok.2
      exact ⟨t,.next hit step tail,World.append kept pres⟩

def Executed (strict : Bool) (r : Host) (q : Program) (w t : World S) :=
  ∃ u j, ArrayLiteral r q.rows w u j ∧
    Visits strict r q.layout j u q.rows w.heap.nodes.length 0 t ∧ w.extendsHeap t

def Verified (strict : Bool) (q : Program) :=
  allowed q.layout.params.system = true ∧ q.rows.isEmpty = false ∧
    ∀ (S : Type) (r : Host) (w : World S),
      Live r q.layout.params w → ∃ t, Executed strict r q w t

theorem verified (ok : check q) (strict : Bool) : Verified strict q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_⟩
  intro S r w live
  obtain ⟨u,j,table⟩ := arrayLiteral r w (xs:=q.rows) ok.1.2
  obtain ⟨t,steps,kept⟩ := visit strict (live.keep table.kept) table.inner table.stream ok.2
  exact ⟨t,u,j,table,steps,World.append table.kept kept⟩

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r, ∃ w t : World Unit, Live r q.layout.params w ∧ Executed strict r q w t := by
  have live := TemporalDistance.Example.live q.layout.params
  obtain ⟨t,steps⟩ := ok.2.2 _ _ _ live
  exact ⟨_,_,t,live,steps⟩

end JsProof.Test262.TemporalLunarPair
