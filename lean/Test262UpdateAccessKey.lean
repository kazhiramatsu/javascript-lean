import Test262UpdateAccessErrors

/-!
The computed key's own method observes and then sets a flag. A repeated
conversion would fail its assertion. The successful derivation includes
Get and PutValue of the very same key.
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


def marked (fn receiver : V) (n : Nat) (h : World) (target self : V) (args : List V) :
    Option (Outcome State V) := do
  guard (args.isEmpty && decide (target = fn) && decide (self = receiver))
  let .primitive (.flag fired) ← ObjectBox.lookup h "propKeyEvaluated" | none
  if fired then return ← CompoundAccess.raiseError .harness h
  return (.normal (num n),put h "propKeyEvaluated" (flag true))

def ops (fn obj : V) (n : Nat) : Hooks State :=
  CompoundAccess.hooks {Compound.conversion with call := marked fn obj n}

structure Probe where
  base : V
  fn : V
  obj : V
  start : World

def probe : Probe :=
  let first := put CompoundAccess.initial "propKeyEvaluated" (flag false)
  let (base,h) := ObjectBox.literalObject first []
  let (fn,t) := ObjectBox.generated h .undef
  let (obj,u) := ObjectBox.literalObject t [(key "toString",fn)]
  ⟨base,fn,obj,u⟩

def plan (strict : Bool) (n : Nat) (op : Operation) : Run :=
  ⟨probe.start,member strict (ops probe.fn probe.obj n) (constant probe.base)
    (constant probe.obj),op⟩

def testKey (strict : Bool) (n : Nat) (op : Operation) : Option World := do
  let (.normal _,t) ← (plan strict n op).exec | none
  guard (decide (ObjectBox.lookup t "propKeyEvaluated" = some (flag true)))
  return t

def KeyObserved (strict : Bool) (n : Nat) (op : Operation) (t : World) : Prop :=
  ∃ v, (plan strict n op).Executed (.normal v,t) ∧
    ObjectBox.lookup t "propKeyEvaluated" = some (flag true)

variable {h t : World} {n : Nat} {op : Operation} {strict : Bool}

theorem first (fn obj : V) (n : Nat) (h : World)
    (fresh : ObjectBox.lookup h "propKeyEvaluated" = some (flag false)) :
    marked fn obj n h fn obj [] =
      some (.normal (num n),put h "propKeyEvaluated" (flag true)) := by
  rw [marked,decide_eq_true (rfl : fn = fn),decide_eq_true (rfl : obj = obj),fresh]; rfl

theorem repeated (fn obj : V) (n : Nat) (h : World)
    (set : ObjectBox.lookup h "propKeyEvaluated" = some (flag true)) :
    marked fn obj n h fn obj [] = CompoundAccess.raiseError .harness h := by
  rw [marked,decide_eq_true (rfl : fn = fn),decide_eq_true (rfl : obj = obj),set]
  cases hit : CompoundAccess.raiseError .harness h <;> rfl

theorem no_second_result {fn obj value : V}
    (set : ObjectBox.lookup h "propKeyEvaluated" = some (flag true)) :
    marked fn obj n h fn obj [] ≠ some (.normal value,t) := by
  rw [repeated fn obj n h set]
  intro impossible
  unfold CompoundAccess.raiseError at impossible
  obtain ⟨ctor,_,next⟩ := unpack impossible
  cases ctor <;> try cases next
  obtain ⟨proto,_,done⟩ := unpack next
  cases proto <;> cases done

theorem testKey_iff : testKey strict n op = some t ↔ KeyObserved strict n op t := by
  unfold testKey
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,more⟩ := unpack ok
    cases status with
    | normal v =>
      obtain ⟨_,check,done⟩ := unpack more
      cases done
      exact ⟨v,Objects.Update.run_iff.mp ran,of_decide_eq_true (guarded check)⟩
    | _ => cases more
  · rintro ⟨_,ran,get⟩
    exact repack (Objects.Update.run_iff.mpr ran) (repack (CompoundAccess.require_eq get) rfl)

theorem KeyObserved.same_location (proof : KeyObserved strict n op t) :
    ∃ boxed obj property keyed raw next old converted new,
      Lineage.coerce (ops probe.fn probe.obj n).realm probe.start probe.base =
        some (.normal obj,boxed) ∧
      Objects.Compound.Property.key (ops probe.fn probe.obj n) boxed probe.obj =
        some (.normal property,keyed) ∧
      Get (ops probe.fn probe.obj n).calls keyed obj property probe.base keyed.nodes.length
        (.normal raw,next) ∧
      Objects.Compound.Converted Compound.arithmetic .sub next raw (.normal old,converted) ∧
      Objects.Update.adjust Compound.ArithmeticNumber.sum op.dir old = some new ∧
      Objects.Compound.Property.Written (ops probe.fn probe.obj n) strict converted
        (probe.base,property) new (.normal (),t) := by
  obtain ⟨v,exec,_⟩ := proof
  obtain ⟨_,_,_,_,obj,boxed,k,keyed,raw,next,old,converted,new,base,index,box,key,get,conv,adj,set,_⟩ :=
    Objects.Update.Property.same_reference (base := constant probe.base)
      (index := constant probe.obj) (hooks := ops probe.fn probe.obj n) exec
  cases base
  cases index
  exact ⟨_,_,_,_,_,_,_,_,_,box,key,get,conv,adj,set⟩
end JsProof.Test262.UpdateAccess
