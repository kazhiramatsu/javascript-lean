import Test262UpdateAccessRead
import ObjectUpdateProperty

/-!
A caught DummyError must carry its declared constructor. A TypeError from a
nullish base is a distinct completion. Unresolvable identifiers fail in
GetValue, independently of the arithmetic direction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Property (Hooks Expression Raw Location)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)

structure Run where
  start : World
  actions : Objects.Update.Actions State Raw Location
  op : Operation

def Run.exec (p : Run) := Objects.Update.run p.actions p.op p.start

def Run.Executed (p : Run) := Objects.Update.Executes p.actions p.op p.start

def member (strict : Bool) (ops : Hooks State) (base index : Expression State) :=
  Objects.Update.Property.actions Compound.arithmetic Compound.ArithmeticNumber.sum
    ops strict base index

def Trial.plan (strict : Bool) (h : World) (trial : Trial) : Run :=
  let (base,t) := trial.base.make h
  let (index,ops,u) := trial.property.make t
  ⟨u,member strict ops (constant base) index,trial.op⟩

def Trial.check (strict : Bool) (h : World) (trial : Trial) : Option World := do
  CompoundAccess.matchError trial.expected (← (trial.plan strict h).exec)

def Trial.Passed (strict : Bool) (h : World) (trial : Trial) (t : World) : Prop :=
  ∃ out, (trial.plan strict h).Executed (out,t) ∧ Matches trial.expected (out,t)

variable {strict : Bool} {h t : World} {trial : Trial} {op : Operation}

theorem trial_iff : trial.check strict h = some t ↔ trial.Passed strict h t := by
  unfold Trial.check
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,exec,observed⟩ := unpack ok
    obtain ⟨matched,rfl⟩ := CompoundAccess.matches_iff.mp observed
    exact ⟨v,Objects.Update.run_iff.mp exec,matched⟩
  · rintro ⟨out,ran,matched⟩
    exact repack (Objects.Update.run_iff.mpr ran)
      (CompoundAccess.matches_iff.mpr ⟨matched,rfl⟩)

def unbound (strict : Bool) (x : String) :
    Objects.Update.Actions State (Option Objects.Compound.Env.Record) Objects.Compound.Env.Record where
  resolve h := Objects.Compound.Env.resolve (CompoundMissing.ctx strict x) h []
  read := Objects.Compound.Env.read (CompoundMissing.ctx strict x)
  arithmetic := Compound.arithmetic
  sum := Compound.ArithmeticNumber.sum
  write := Objects.Compound.Env.write (CompoundMissing.ctx strict x)

def missing (strict : Bool) (x : String) (op : Operation) : Option World := do
  guard (Realm.scriptIdentifier x)
  let (.throwValue e,t) ← Objects.Update.run (unbound strict x) op CompoundEnv.initial | none
  guard (CompoundMissing.observe t e .instanceOf)
  return t

def Missing (strict : Bool) (x : String) (op : Operation) (t : World) : Prop :=
  Realm.scriptIdentifier x = true ∧ ∃ e,
    Objects.Update.Executes (unbound strict x) op CompoundEnv.initial (.throwValue e,t) ∧
    CompoundMissing.observe t e .instanceOf = true

theorem missing_iff {x : String} : missing strict x op = some t ↔ Missing strict x op t := by
  unfold missing
  constructor
  · intro ok
    obtain ⟨_,localName,ok⟩ := unpack ok
    obtain ⟨⟨status,u⟩,executed,more⟩ := unpack ok
    cases status with
    | throwValue e =>
      obtain ⟨_,observed,done⟩ := unpack more
      cases done
      exact ⟨guarded localName,e,Objects.Update.run_iff.mp executed,guarded observed⟩
    | _ => cases more
  · rintro ⟨fresh,e,executed,observed⟩
    rw [fresh,Objects.Update.run_iff.mpr executed]
    have done : (guard (CompoundMissing.observe t e .instanceOf) : Option Unit) = some () := by
      rw [observed]; rfl
    exact repack rfl (repack rfl (repack done rfl))

theorem unbound_fails (strict : Bool) (x : String) (op : Operation) (h : World) :
    Objects.Update.run (unbound strict x) op h =
      some (.throwValue (CompoundEnv.referenceError h).1,(CompoundEnv.referenceError h).2) :=
  Objects.Update.read_failed (first := none) (t := h) rfl rfl

theorem Missing.early {x : String} (proof : Missing strict x op t) :
    Realm.scriptNames.contains x = false ∧ t = (CompoundEnv.referenceError CompoundEnv.initial).2 := by
  obtain ⟨localName,e,executed,_⟩ := proof
  have hit := Objects.Update.run_iff.mpr executed
  rw [unbound_fails] at hit
  cases hit
  exact ⟨Realm.not_global localName,rfl⟩
end JsProof.Test262.UpdateAccess
