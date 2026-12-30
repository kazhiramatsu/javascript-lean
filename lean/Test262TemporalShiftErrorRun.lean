import Test262TemporalShiftErrorSteps

/-!
Install the option bag and expected labels once. The initial receiver, target and proxy remain reachable through the full execution, even after a second construction or an exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

def Executed (strict : Bool) (e : Env) (p : Program) (w t : World S) :=
  ∃ reject a h i j u v q, Policy p reject ∧
    Installed e.base p.bag p.labels w a h i u ∧
    Bound strict "expected" (.object a) ∧ Bound strict "options" (.object i) ∧
    Defined strict e "instance" p.first u j v ∧
    Step strict e p p.first p.trial reject a h i j v q ∧
    Finish strict e p p.first reject a h i j q p.rest t ∧
    Held e p.first t j ∧ Handles p.bag p.labels t a h i ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  admitted p.first.family = true ∧
    ∀ (S : Type) e (w : World S), Context e p.first.family w → ∃ t, Executed strict e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨valid,reject,options,good,tail⟩ := accepted ok
  refine ⟨valid,?_⟩
  intro S e w ctx
  obtain ⟨a,h,i,u,setup,handles,wu⟩ := install e.base w p.bag options.size
  obtain ⟨j,v,built⟩ := defined strict "instance" (ctx.keep wu) good
  have wv := World.append wu built.ext
  obtain ⟨q,first⟩ := step strict (ctx.keep wv) (handles.later built.ext)
    built.retained options good
  have wq := World.append wv first.ext
  obtain ⟨t,completed,qt⟩ := finish strict (ctx.keep wq) first.handles first.receiver options tail
  exact ⟨t,reject,a,h,i,j,u,v,q,options,setup,bound _ _ _,bound _ _ _,built,first,completed,
    first.receiver.keep qt,first.handles.later qt,World.append wq qt⟩

theorem realized (ok : Verified strict p) :
    ∃ e, ∃ w t : World Unit, Context e p.first.family w ∧ Executed strict e p w t := by
  have ctx := possible ok.1
  obtain ⟨t,completed⟩ := ok.2 _ _ _ ctx
  exact ⟨_,_,_,ctx,completed⟩

end JsProof.Test262.TemporalShiftError
