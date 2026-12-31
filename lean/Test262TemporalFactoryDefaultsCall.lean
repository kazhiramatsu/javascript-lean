import Test262TemporalFactoryDefaultsRealm

/-!
Replay each option expression on the same argument. Resolve the factory before evaluating the options, read the supplied fields and options, create a fresh result, and read the asserted getters from that result. Carry all heap extensions into the next call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}
variable {q : Setup} {a : Row} {rows : List Row} {p : Program}
open TemporalBuiltin (Resolved resolved)
open TemporalReplica (Inspected)

structure Observed (q : Setup) (v : Payload) (a : Row) (j : ObjectId) (z : World S) : Prop where
  instanceOf : Target.Instance z.heap q.temporal.ctor j
  obtained : Inspected q.temporal z j j v.family (projections a.result)
  reference : TemporalReplica.Reference v (defaultRef v)
  exact : TemporalDefault.Matches v a.result

theorem observed (h : Ready q v.family z) (made : World.Created t q.temporal.proto v j z)
    (ok : Assertion v a) : Observed q v a j z :=
  ⟨Target.instance_of (IntrinsicOwn.HasSlot.read h.api.prototype _)
     (.found (Target.parentOf made.2.2.1 rfl)),
   TemporalReplica.inspected h.api made made ok.fields, ok.reference, ok.values⟩

structure Call (strict : Bool) (q : Setup) (f : Family) (x : Item) (y : V)
    (a : Row) (w t z : World S) (i j : ObjectId) (v : Payload) : Prop where
  method : Resolved strict w.heap q.temporal.root q.temporal.factory (.method f.name false "from")
  value : Held q.runtime w x y
  settings : Allocated q.runtime q.functionProto a.form w i t
  access : Accessed q.runtime t f x y
  defaults : TemporalInlineOptions.Settings t i (.factory f)
  result : ValueOf f x v
  family : v.family = f
  create : t.create q.temporal.proto v = some (j,z)
  created : World.Created t q.temporal.proto v j z
  observed : Observed q v a j z
  kept : w.extendsHeap z

theorem call (strict : Bool) (ctx : Ready q f w) (held : Held q.runtime w x y)
    (actual : ValueOf f x v) (fam : v.family = f) (valid : v.valid = true)
    (ok : agrees v a = true) : ∃ t z i j, Call strict q f x y a w t z i j v := by
  have test := assertion ok
  obtain ⟨i,t,options,defaults⟩ := allocate ctx.parents test.allowed f
  obtain ⟨j,z,create,made⟩ := World.created t q.temporal.proto valid
  have ext := World.append options.preserved made.2.2.2.2.2.2
  have endCtx : Ready q v.family z := by rw [fam]; exact ctx.keep ext
  exact ⟨_,_,_,_,resolved _ (.method ctx.api.owner ctx.api.factory),held,options,
    access (held.later options.preserved) (ctx.clean.preserved options.preserved) actual,
    defaults,actual,fam,create,made,observed endCtx made test,ext⟩

inductive Sequence (strict : Bool) (q : Setup) (f : Family) (x : Item) (y : V) (v : Payload) :
    List Row → World S → World S → Prop where
  | nil {w : _} : Sequence strict q f x y v [] w w
  | step {a rest w t z u i j : _} : Call strict q f x y a w t u i j v →
    Sequence strict q f x y v rest u z → Sequence strict q f x y v (a::rest) w z

theorem sequence (strict : Bool) (ctx : Ready q f w) (held : Held q.runtime w x y)
    (ok : Checked f rows x v) :
    ∃ z, Sequence strict q f x y v rows w z ∧ w.extendsHeap z := by
  obtain ⟨actual,fam,valid,all⟩ := ok
  induction rows generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons a rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨_,_,_,_,step⟩ := call strict ctx held actual fam valid all.1
    obtain ⟨_,later,ext⟩ := ih (ctx.keep step.kept) (held.later step.kept) all.2
    exact ⟨_,.step step later,World.append step.kept ext⟩

end JsProof.Test262.TemporalFactoryDefaults
