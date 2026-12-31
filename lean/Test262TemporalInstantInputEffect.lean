import Test262TemporalInstantInputRead

/-!
Allocate only after conversion and bounds checks. Resolve both getters against the instance bound by the declaration. Constructor, getter and exception objects survive each heap extension.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalBuiltin (ValueSlot Resolved resolved)
open IntrinsicOwn (HasSlot Reads)
open TemporalAccessor (Obtained)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending)
open TemporalAccessor (Bind)
variable {S : Type} {r : Realm} {w t : World S} {e g : Env}

def Observed (r : Realm) (t : World S) (i : ObjectId) (test : Bool)
    (ms : Option Int) (ns : Int) :=
  (test = true → Target.Instance t.heap r.ctor i) ∧
    (∀ m, ms = some m → Obtained r.ms msField t i (.integer m)) ∧
    Obtained r.toRealm nsField t i (.big ns)

theorem observed {ms name test n i} (live : Live r t)
    (made : World.Created w r.proto (.instant n) i t)
    (ok : (Expect.reads name test ms n).Valid) : Observed r t i test ms n := by
  refine ⟨fun _ => instanceOf live made,?_,TemporalAccessor.obtained live.ns made rfl rfl⟩
  intro m eq
  cases eq
  have same : Now.millis n = m := ok.1
  cases same
  exact TemporalAccessor.obtained live.ms made rfl rfl

inductive Effect (strict : Bool) (r : Realm) (w : World S) (e : Env) :
    Expect → World S → Env → Prop where
  | failure {k t} : Caught r w t k → Effect strict r w e (.fails k) t e
  | success {name test ms n i t g} :
    w.create r.proto (.instant n) = some (i,t) →
    World.Created w r.proto (.instant n) i t →
    Bind strict i name e g → Observed r t i test ms n →
    Effect strict r w e (.reads name test ms n) t g

theorem bind {x : Option String} {ks : List Key} (strict : Bool) (i : ObjectId)
    (pending : Pending e (match x with | none => ks | some y => key y :: ks))
    (distinct : (match x with | none => ks | some y => key y :: ks).Nodup) :
    ∃ g, Bind strict i x e g ∧ g.target = e.target ∧ Pending g ks ∧ ks.Nodup := by
  cases x with
  | none => exact ⟨e,.inline,rfl,pending,distinct⟩
  | some y =>
    change (key y :: ks).Nodup at distinct
    obtain ⟨g,init,rest⟩ := TopLevel.Constants.start strict (.object i) distinct pending
    exact ⟨g,.bound init,init.global,rest,(List.nodup_cons.mp distinct).2⟩

theorem effect (strict : Bool) (live : Live r w) {a : Row} {rs : Program}
    (h : Checked a) (pending : Pending e (names (a::rs)))
    (distinct : (names (a::rs)).Nodup) :
    ∃ t g, Effect strict r w e a.expect t g ∧ w.extendsHeap t ∧
      Pending g (names rs) ∧ (names rs).Nodup ∧ g.target = e.target := by
  obtain ⟨entry,arg,expect⟩ := a
  cases expect with
  | fails k =>
    obtain ⟨t,error,ext⟩ := caught live k
    exact ⟨t,e,.failure error,ext,pending,distinct,rfl⟩
  | reads name test ms n =>
    have valid : (Payload.instant n).valid = true := inside (h.input 0).2
    obtain ⟨i,t,created,made⟩ := World.created w r.proto valid
    have ext := made.2.2.2.2.2.2
    obtain ⟨g,init,target,rest,tail⟩ := bind (x := name) (ks := names rs) strict i pending distinct
    have reads := observed (name := name) (test := test) (ms := ms) (live.later ext) made h.fields
    exact ⟨t,g,.success created made init reads,ext,rest,tail,target⟩

end JsProof.Test262.TemporalInstantInput
