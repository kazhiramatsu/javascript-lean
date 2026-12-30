import Test262TemporalFieldCopyAssert
import Test262TemporalRelationsScope

/-!
Execute each call in the evolving heap, reading the same receiver. Later bindings stay in the temporal dead zone until their own initializer returns.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)
open TemporalRelations (Bound Pending Initialized Declare)
open TopLevel (Env)

def labels : List Task → List Key
  | [] => []
  | q :: qs => match q.store with
    | some n => key n :: labels qs
    | none => labels qs

/-- If the call was bound, the subsequent assertions read that very
object from the just-initialized lexical cell. -/
inductive Result (strict mutable : Bool) (e : Env) (j : ObjectId) : Option String → Env → Prop where
  | inline : Result strict mutable e j none e
  | stored : Initialized (.script strict) mutable e (key n) j f →
      f.read (.script strict) (key n) = some (.object j) →
      Result strict mutable e j (some n) f

inductive Steps (strict mutable : Bool) (src : Key) (i : ObjectId) (x : Payload) :
    Env → World S → List Task → Env → World S → Prop where
  | done : Steps strict mutable src i x e w [] e w
  | step {e f h : Env} {q : Task} {w u z : World S} :
      e.read (.script strict) src = some (.object i) →
      Called strict i x w q.changes q.form j y u →
      Result strict mutable e j q.store f →
      Passed u j y q.expected →
      Steps strict mutable src i x f u qs h z →
      Steps strict mutable src i x e w (q::qs) h z

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}
variable {e : Env} {src : Key} {qs : List Task} {mutable : Bool}

theorem storeResult (strict : Bool) (j : ObjectId) (q : Task)
    (bound : Bound mutable e src i) (rest : Pending mutable e (labels (q::qs))) :
    ∃ f, Result strict mutable e j q.store f ∧ Bound mutable f src i ∧
      Pending mutable f (labels qs) ∧ f.target = e.target := by
  cases ho : q.store with
  | none =>
    simp only [labels,ho] at rest
    exact ⟨_,.inline,bound,rest,rfl⟩
  | some n =>
    simp only [labels,ho] at rest
    obtain ⟨f,init,more⟩ := rest.start (.script strict) j
    exact ⟨_,.stored init (init.now.read _),init.keeps bound,more,init.target⟩

theorem steps (strict : Bool) (h : Receiver w i x)
    (bound : Bound mutable e src i) (rest : Pending mutable e (labels qs))
    (ok : qs.all (checkTask x) = true) :
    ∃ f z, Steps strict mutable src i x e w qs f z ∧ f.target = e.target ∧
      Bound mutable f src i ∧ Receiver z i x ∧ w.extendsHeap z := by
  induction qs generalizing e w with
  | nil => exact ⟨e,w,.done,rfl,bound,h,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨j,u,y,called,pass,wu⟩ := attempt strict h ok.1
    obtain ⟨f,result,same,more,old⟩ := storeResult strict j q bound rest
    obtain ⟨env,z,tail,keep,last,value,uz⟩ := ih called.retained same more ok.2
    exact ⟨env,z,.step (bound.read _) called result pass tail,keep.trans old,last,value,World.append wu uz⟩

end JsProof.Test262.TemporalFieldCopy
