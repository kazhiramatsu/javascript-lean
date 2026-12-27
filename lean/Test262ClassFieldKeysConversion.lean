import Test262ClassFieldKeysRealm

/-!
Every captured object key uses GetMethod on @@toPrimitive with the
string hint. A thrown result is terminal. Both ordinary and exotic
paths retain symbol identity rather than rendering a description.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

open Objects.Compound.Property (Hooks)
open Conversion.Exotic (Converts)

def Preserved (v : V) (k : Key) : Prop :=
  match k with
  | .symbol id => v = .symbol id
  | .string s => ObjectBox.text v = some s

variable {h t : World} {v e : V} {id : ObjectId} {k : Key}

theorem converted
    (ran : CompoundAccess.toKey operations h v = some (.normal k,t)) :
    ∃ p, Converts operations 11 h (some .string) v (.normal p,t) ∧ Preserved p k := by
  unfold CompoundAccess.toKey at ran
  obtain ⟨⟨result,u⟩,step,ok⟩ := unpack ran
  cases result with
  | typeError | throwValue => cases ok
  | normal p =>
    have valid := Conversion.Exotic.run_iff.mp step
    cases p with
    | symbol i =>
      cases ok
      exact ⟨_,valid,rfl⟩
    | object => cases ok
    | primitive datum =>
      obtain ⟨_,str,done⟩ := unpack ok
      cases done
      exact ⟨_,valid,str⟩

theorem conversion_throw
    (failed : Converts operations 11 h (some .string) (.object id) (.throwValue e,t)) :
    Objects.Compound.Property.key runner.hooks h (.object id) = some (.throwValue e,t) := by
  change CompoundAccess.toKey operations h (.object id) = _
  rw [CompoundAccess.toKey,Objects.Compound.chain,Conversion.Exotic.run_iff.mpr failed]
  rfl

def Captures (h : World) (v : V) (k : Key) (t : World) :=
  ∃ p, Converts operations 11 h (some .string) v (.normal p,t) ∧ Preserved p k

theorem captures
    (ok : Objects.Compound.Property.key runner.hooks h v = some (.normal k,t)) :
    Captures h v k t := by
  cases v with
  | object => exact converted ok
  | symbol =>
    cases ok
    exact ⟨_,rfl,rfl⟩
  | primitive d =>
    cases d with
    | text =>
      cases ok
      exact ⟨_,rfl,rfl⟩
    | _ => exact converted ok

inductive Ordered : World → List Item → List (Pending Expression) → World → Prop where
  | nil {h : World} : Ordered h [] [] h
  | cons {h t : World} {v : V} {k : Key} {x : Item} {xs ys} {u w : World} :
      names h x.name = some (.normal v,t) → Captures t v k u →
      Ordered u xs ys w → Ordered h (x::xs) (⟨x.isStatic,k,x.init⟩::ys) w

theorem ordered {xs ys} (ok : Captured runner.hooks runner.name h xs ys t) :
    Ordered h xs ys t := by
  induction ok with
  | nil => exact .nil
  | cons name hit _ ih => exact .cons name (captures hit) ih

theorem never_string {s : Text} {sym} :
    ¬ Preserved (.symbol sym) (.string s) := by
  intro bad
  cases bad

theorem precedence {m : V} {r : Outcome State V}
    (get : operations.get h id (.symbol 11) = some (.normal m,t))
    (present : Conversion.Exotic.absent m = false)
    (callable : operations.callable t m = true)
    (invoke : operations.call t m (.object id) [Conversion.Exotic.argument (some .string)] = some r)
    {result : Outcome State V}
    (ok : Converts operations 11 h (some .string) (.object id) result) :
    result = Conversion.Exotic.conclude r := by
  apply Option.some.inj
  exact (Conversion.Exotic.run_iff.mpr ok).symm.trans (Conversion.Exotic.run_iff.mpr
    (show Converts operations 11 h (some .string) (.object id) _ from
      Conversion.Exotic.FromObject.called get present callable invoke))
end JsProof.Test262.ClassFieldKeys
