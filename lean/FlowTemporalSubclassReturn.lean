import FlowTemporalSubclassInvoke

/-!
Resolve both intrinsic paths in the prepared graph. Every trial checks
identity and prototype creation. The poison-species trial omits the payload
callback exactly as the helper does.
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

open TemporalWorld (path path_step)

def inspect (c : Trial) (e : Expect) (y : ResultValue) (i : ObjectId) : Code S Unit :=
  if c.observes then
    .read fun t => seq (ensure (decide (t.internal i = some y.payload))) (observe y e)
  else .done ()

theorem inspect_iff :
    Flow.Runs sys (inspect c e y i) w () t ↔
    (c.observes = true → ∃ v, w.internal i = some v ∧ v = y.payload ∧ Observed y e) ∧ w = t := by
  rw [inspect]
  by_cases yes : c.observes = true
  · rw [ite_eq_left yes,Flow.Runs.read_iff,test_step,decide_eq_true_eq,observe_iff]
    constructor
    · exact fun ⟨hit,seen,same⟩ => ⟨fun _ => ⟨_,hit,rfl,seen⟩,same⟩
    · rintro ⟨obs,same⟩
      obtain ⟨v,hit,rfl,seen⟩ := obs yes
      exact ⟨hit,seen,same⟩
  · rw [ite_eq_right yes,Flow.Runs.done_iff]
    exact and_congr_left' ⟨fun _ pos => False.elim (yes pos),fun _ => rfl⟩

def finish (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (c : Trial) (self : V) : Code S (ResultValue × ObjectId) :=
  seq (path strict {} r.root r.parent (.instanceProto p.request.family.name)) <|
    seq (path strict {} r.root r.method p.request.target) <|
      (call r p.request self).bind fun pair =>
        seq (inspect c p.expect pair.1 pair.2) (.done pair)

theorem finish_iff :
    Flow.Runs sys (finish strict r p c self) z (y,i) t ↔ Returned strict r p c y z self i t := by
  rw [finish,path_step,path_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨parent,method,⟨v,j⟩,_,op,rest⟩
    obtain ⟨_,checked,done⟩ := seq_iff.mp rest
    obtain ⟨seen,rfl⟩ := inspect_iff.mp checked
    cases done
    have normal := call_iff.mp op
    obtain ⟨_,_,_,fresh⟩ := steps.mp normal
    have made := allocation fresh
    exact ⟨parent,method,normal,made,made.sameState.1,seen⟩
  · intro h
    exact ⟨h.parent,h.method,(y,i),t,call_iff.mpr h.normal,
      seq_iff.mpr ⟨_,inspect_iff.mpr ⟨h.observations,rfl⟩,.done⟩⟩

theorem answer_for (entry : Entered w r p c b z self) (good : Computed p b y)
    {v : ResultValue} (out : Returned strict r p c v z self i t) : v = y := by
  obtain ⟨a,read,seen,_⟩ := steps.mp out.normal
  cases Option.some.inj (read.symm.trans entry.read)
  exact Option.some.inj (seen.symm.trans good.invoked)

end JsProof.Test262.TemporalSubclassComposition
