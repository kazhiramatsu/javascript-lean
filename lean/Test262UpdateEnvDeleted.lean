import Test262UpdateEnvPlan

/-!
The strict update must throw from PutValue after a normal read and
numeric conversion. The checked counter skips the increment after
the update and includes the one after assert.throws returns.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)


structure Target where
  getter : ObjectId
  receiver : ObjectId
  before : World

def Deleted.target (trial : Deleted) : Target :=
  let (getter,receiver,before) := create (put initial "count" (num trial.count)) trial.withScope
  ⟨getter,receiver,before⟩

def Deleted.plan (trial : Deleted) (start : World) : Plan :=
  let obj := trial.target.receiver
  let calls := callback trial.target.getter obj trial.update.old
  ⟨context true calls,[.object obj trial.withScope],trial.update.op,start⟩

def Deleted.check (trial : Deleted) : Option World := do
  let start ← increment trial.target.before
  let p := trial.plan start
  let i := trial.target.receiver
  let (v,t) ← p.deleted i trial.withScope
  let (.throwValue error,u) ← p.actions.write t (.object i trial.withScope) v | none
  guard (referenceMatch u error)
  let last ← increment u
  guard (decide (ObjectBox.lookup last "count" = some trial.expected))
  let .none ← search last i property last.nodes.length | none
  return last

def Deleted.Passed (trial : Deleted) (h : World) : Prop :=
  ∃ start v t error u,
    increment trial.target.before = some start ∧
    (trial.plan start).Ready (.object trial.target.receiver trial.withScope) v t ∧
    Search t trial.target.receiver property t.nodes.length none ∧
    referenceError t = (error,u) ∧ referenceMatch u error = true ∧
    increment u = some h ∧ ObjectBox.lookup h "count" = some trial.expected ∧
    Search h trial.target.receiver property h.nodes.length none

variable {trial : Deleted} {h : World}

theorem Deleted.gone {start : World} {v : V} {t : World}
    (absent : Search t trial.target.receiver property t.nodes.length none) :
    (trial.plan start).actions.write t (.object trial.target.receiver trial.withScope) v =
      some (.throwValue (referenceError t).1,(referenceError t).2) := by
  change Objects.Compound.Env.putBinding (trial.plan start).context t trial.target.receiver v = _
  rw [Objects.Compound.Env.strict_deleted rfl absent]
  rfl

theorem strict_iff : trial.check = some h ↔ trial.Passed h := by
  rw [Deleted.check]
  constructor
  · intro ok
    obtain ⟨start,pre,next⟩ := unpack ok
    obtain ⟨⟨value,t⟩,op,next⟩ := unpack next
    obtain ⟨ready,absent⟩ := deleted_iff.mp op
    obtain ⟨⟨out,u⟩,set,next⟩ := unpack next
    rw [Deleted.gone (trial := trial) (start := start) absent] at set
    cases set
    obtain ⟨_,caught,next⟩ := unpack next
    obtain ⟨last,post,next⟩ := unpack next
    obtain ⟨_,count,next⟩ := unpack next
    obtain ⟨found,search,done⟩ := unpack next
    cases found <;> cases done
    exact ⟨_,_,_,_,_,pre,ready,absent,rfl,guarded caught,post,of_decide_eq_true (guarded count),
      search_iff.mpr search⟩
  · rintro ⟨start,value,t,error,u,pre,ready,absent,err,caught,post,count,search⟩
    have write := Deleted.gone (v := value) (trial := trial) (start := start) absent
    rw [err] at write
    refine repack pre (repack (deleted_iff.mpr ⟨ready,absent⟩)
      (repack write (repack (x := ()) ?_ (repack post (repack (require_eq count)
        (repack search.run rfl))))))
    change guard (referenceMatch u error = true) = some ()
    rw [caught]; rfl

theorem Deleted.Passed.at_write (ok : trial.Passed h) :
    ∃ start error u,
      (trial.plan start).Executed (.throwValue error,u) ∧ referenceMatch u error = true ∧
      increment trial.target.before = some start ∧ increment u = some h ∧
      ObjectBox.lookup h "count" = some trial.expected ∧
      Search h trial.target.receiver property h.nodes.length none := by
  obtain ⟨start,value,t,error,u,pre,ready,absent,err,caught,post,count,search⟩ := ok
  have write := Deleted.gone (v := value) (trial := trial) (start := start) absent
  rw [err] at write
  exact ⟨start,error,u,ready.thrown write,caught,pre,post,count,search⟩
end JsProof.Test262.UpdateEnv
