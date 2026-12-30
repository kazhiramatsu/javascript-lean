import Test262SmGeneratorRowsLiteral
import Test262GeneratorPause

/-!
The relay yields the very same row object in a fresh ordinary result. Every legal next history up to exhaustion gives exactly this ordered list and resulting store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRows
open Objects
open Values (Text Number)
open GeneratorMeta (V num Store key)

open GeneratorControl (Flow)

def make (h : Store) (v : V) (done : Bool) := IteratorResult.create h 0 v done

def host (h : Store) (v : V) : Option (V × Store) :=
  some (.object (make h v false).1,(make h v false).2)

def resume (body : Flow V) (q : YieldDelegate.Request) : Flow V :=
  match q.method with
  | .next => body
  | .raise => .stop (.thrown q.value)
  | .leave => .stop (.returned q.value)

def body : List V → Flow V
  | [] => .stop .normal
  | v::vs => .perform v (fun result => .pause result (resume (body vs)))

abbrev State := GeneratorPause.State V Store
def start (h : Store) (vs : List V) : State := ⟨.start (body vs),h⟩

inductive Yields : State → List V → Store → Prop where
  | done : GeneratorPause.Observed host make s .undef (.normal i,⟨.closed,h⟩) →
      IteratorResult.Created s.store 0 .undef true i h → Yields s [] h
  | step : GeneratorPause.Observed host make s .undef (.normal i,t) →
      IteratorResult.Created s.store 0 v false i t.store →
      Yields t vs h → Yields s (v::vs) h

theorem yielded (h : Store) (vs : List V) :
    ∃ t, Yields (start h vs) vs t ∧ Preserves h t := by
  induction vs generalizing h with
  | nil =>
    exact ⟨(make h .undef true).2,
      .done (GeneratorPause.observed_iff.mp rfl) (IteratorResult.created _ _ _ _),
      (IteratorResult.created _ _ _ _).2.2.1⟩
  | cons v vs ih =>
    let s : State := ⟨.paused (resume (body vs)),(make h v false).2⟩
    obtain ⟨t,seen,kept⟩ := ih s.store
    have tail : Yields s vs t := by
      cases seen with
      | done run fresh => exact .done run fresh
      | step run fresh more => exact .step run fresh more
    have step : GeneratorPause.Observed host make (start h (v::vs)) .undef
        (.normal (make h v false).1,s) := GeneratorPause.observed_iff.mp rfl
    refine ⟨t,.step step (IteratorResult.created _ _ _ _) tail,?_⟩
    intro i o node
    exact kept _ _ (Heap.allocate_preserves node _)

theorem Yields.unique {s xs t ys u} (a : Yields s xs t) (b : Yields s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | done step result =>
    cases b with
    | done r _ =>
      have e := (Prod.mk.inj (GeneratorPause.Observed.unique step r)).2
      cases e; exact ⟨rfl,rfl⟩
    | step r read _ =>
      obtain ⟨one,two⟩ := Prod.mk.inj (GeneratorPause.Observed.unique step r)
      cases one; cases two
      cases result.2.1.symm.trans read.2.1
  | step step result _ ih =>
    cases b with
    | done r read =>
      obtain ⟨one,two⟩ := Prod.mk.inj (GeneratorPause.Observed.unique step r)
      cases one; cases two
      cases result.2.1.symm.trans read.2.1
    | step r read more =>
      obtain ⟨one,two⟩ := Prod.mk.inj (GeneratorPause.Observed.unique step r)
      cases one; cases two
      have val := result.2.1.symm.trans read.2.1
      obtain ⟨same,out⟩ := ih more
      cases val
      exact ⟨congrArg (List.cons _) same,out⟩

end JsProof.Test262.SmGeneratorRows
