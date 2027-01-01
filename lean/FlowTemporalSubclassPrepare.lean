import FlowTemporalSubclassScaffold

/-!
Construct the receiver. In the static case only the explicit subclass
reads the inherited method. Otherwise the read starts at the actual instance
and can traverse the decorated parent before reaching the intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

open TemporalWorld (checkAt checkAt_iff)

def prepare (r : TemporalSubclass.Realm) (c : Trial) (b : Option Payload) : Code S V :=
  (seed r c).bind fun a => match b with
    | none => .done (c.direct a.id a.fn a.sym)
    | some x => instancePlan r c (a.desc c) x

theorem prepare_iff :
    Flow.Runs sys (prepare r c b) w self z ↔ start w r c b = (z,self) := by
  rw [prepare,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,initial,rest⟩
    obtain ⟨rfl,rfl⟩ := seed_iff.mp initial
    cases b with
    | none => cases rest; rfl
    | some x =>
      obtain ⟨rfl,rfl⟩ := instance_iff.mp rest
      rfl
  · intro hit
    refine ⟨_,_,seed_iff.mpr ⟨rfl,rfl⟩,?_⟩
    cases b with
    | none => cases hit; exact .done
    | some x => cases hit; exact instance_iff.mpr ⟨rfl,rfl⟩

def resolve (r : TemporalSubclass.Realm) (q : Request) (c : Trial) (a : Names) :
    Option Payload → V → Code S Unit
  | none,_ => if c = .staticSubclass then checkAt 3 a.fn (key q.method) (.object r.method)
              else .done ()
  | some _,.object i => checkAt 3 i (key q.method) (.object r.method)
  | _,_ => .blocked "Temporal instance receiver required"

theorem static_method {a : Names} :
    Flow.Runs sys (resolve r q c a none self) z () t ↔
    (c = .staticSubclass → MethodRead z q a.fn r.method) ∧ z = t := by
  rw [resolve]
  by_cases hit : c = .staticSubclass
  · rw [ite_eq_left hit,checkAt_iff]
    exact and_congr_left' ⟨fun read _ => read,fun h => h hit⟩
  · rw [ite_eq_right hit,Flow.Runs.done_iff]
    exact and_congr_left' ⟨fun _ eq => False.elim (hit eq),fun _ => rfl⟩

theorem instance_method {a : Names} :
    Flow.Runs sys (resolve r q c a (some x) (.object i)) z () t ↔
      MethodRead z q i r.method ∧ z = t := checkAt_iff

theorem instance_start (ok : start w r c (some x) = (z,self)) :
    Prepared (scaffold w r c) r c ((names w).desc c) x
      (decorate (scaffold w r c) r c ((names w).desc c)).heap.nodes.length z ∧
    self = .object (decorate (scaffold w r c) r c ((names w).desc c)).heap.nodes.length := by
  cases ok
  exact ⟨installed _ _ _ _ _,rfl⟩

end JsProof.Test262.TemporalSubclassComposition
