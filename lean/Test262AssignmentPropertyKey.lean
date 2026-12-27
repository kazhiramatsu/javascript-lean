import Test262AssignmentPropertyErrors

/-!
The object's toString assertion fails on a second conversion. Keep
the written value and post-conversion heap as stronger observations.
The return-only expression closure uses its allocated function result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentProperty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Hooks Expression Raw)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)
open Objects.Assignment (Actions Executes)

def marked (fn receiver : V) (name : Text) (h : World) (target self : V) (args : List V) :
    Option (Outcome State V) := do
  guard (args.isEmpty && decide (target = fn) && decide (self = receiver))
  let .primitive (.flag fired) ← ObjectBox.lookup h "propKeyEvaluated" | none
  if fired then return ← CompoundAccess.raiseError .harness h
  return (.normal (.primitive (.text name)),put h "propKeyEvaluated" (flag true))

def ops (fn obj : V) (name : Text) : Hooks State :=
  CompoundAccess.hooks {Compound.conversion with call := marked fn obj name}


structure Probe where
  base : ObjectId
  fn : V
  obj : V
  expr : V
  start : World

def prepareProbe (v : V) : Probe :=
  let first := put CompoundAccess.initial "propKeyEvaluated" (flag false)
  let (base,h) := first.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (fn,t) := ObjectBox.generated h .undef
  let (obj,u) := ObjectBox.literalObject t [(key "toString",fn)]
  let (expr,w) := ObjectBox.generated u v
  ⟨base,fn,obj,expr,w⟩

def Probe.call (p : Probe) (h : World) : Option (Outcome State V) := do
  let .object id := p.expr | none
  return (.normal (← ObjectBox.functionResult h id),h)

def Probe.plan (p : Probe) (name : Text) : Plan :=
  ⟨.ordinary (.object p.base),p.start,ops p.fn p.obj name,constant p.obj,p.call⟩

def Probe.test (strict : Bool) (name : Text) (v : V) (p : Probe) : Option World := do
  let (.normal result,t) ← (p.plan name).run strict | none
  guard (decide (result = v))
  guard (decide (ObjectBox.lookup t "propKeyEvaluated" = some (flag true)))
  let o ← t.node p.base
  guard (decide (o.own (.string name) = some (.fresh v)))
  return t

def Probe.Observed (strict : Bool) (name : Text) (v : V) (p : Probe) (t : World) : Prop :=
  (p.plan name).Executed strict (.normal v,t) ∧
    ObjectBox.lookup t "propKeyEvaluated" = some (flag true) ∧
    ∃ o, t.node p.base = some o ∧ o.own (.string name) = some (.fresh v)

variable {h t : World} {name : Text} {v : V} {strict : Bool} {p : Probe}

theorem first (fn obj : V) (name : Text) (h : World)
    (fresh : ObjectBox.lookup h "propKeyEvaluated" = some (flag false)) :
    marked fn obj name h fn obj [] =
      some (.normal (.primitive (.text name)),put h "propKeyEvaluated" (flag true)) := by
  rw [marked,decide_eq_true (rfl : fn = fn),decide_eq_true (rfl : obj = obj),fresh]; rfl

theorem repeated (fn obj : V) (name : Text) (h : World)
    (set : ObjectBox.lookup h "propKeyEvaluated" = some (flag true)) :
    marked fn obj name h fn obj [] = CompoundAccess.raiseError .harness h := by
  rw [marked,decide_eq_true (rfl : fn = fn),decide_eq_true (rfl : obj = obj),set]
  cases hit : CompoundAccess.raiseError .harness h <;> rfl

theorem no_second_result {fn obj value : V}
    (set : ObjectBox.lookup h "propKeyEvaluated" = some (flag true)) :
    marked fn obj name h fn obj [] ≠ some (.normal value,t) := by
  rw [repeated fn obj name h set]
  intro impossible
  unfold CompoundAccess.raiseError at impossible
  obtain ⟨ctor,_,next⟩ := unpack impossible
  cases ctor <;> try cases next
  obtain ⟨proto,_,done⟩ := unpack next
  cases proto <;> cases done


theorem test_iff : p.test strict name v = some t ↔ p.Observed strict name v t := by
  unfold Probe.test
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,more⟩ := unpack ok
    cases status with
    | normal value =>
      obtain ⟨_,eq,more⟩ := unpack more
      obtain ⟨_,checked,more⟩ := unpack more
      obtain ⟨o,node,more⟩ := unpack more
      obtain ⟨_,slot,done⟩ := unpack more
      cases done
      rw [of_decide_eq_true (guarded eq)] at ran
      exact ⟨exec_iff.mp ran,of_decide_eq_true (guarded checked),o,node,
        of_decide_eq_true (guarded slot)⟩
    | _ => cases more
  · rintro ⟨ran,seen,_,node,slot⟩
    exact repack (exec_iff.mpr ran) (repack (CompoundAccess.require_eq rfl)
      (repack (CompoundAccess.require_eq seen) (repack node (repack (CompoundAccess.require_eq slot) rfl))))

theorem Probe.Observed.order (ok : p.Observed strict name v t) :
    ∃ after property converted out,
      p.call p.start = some (.normal v,after) ∧
      Objects.Compound.Property.key (ops p.fn p.obj name) after p.obj =
        some (.normal property,converted) ∧
      Set (ops p.fn p.obj name).calls converted p.base property v (.object p.base)
        converted.nodes.length out ∧ Objects.Compound.setResult strict out = (.normal (),t) := by
  obtain ⟨_,_,_,_,state,base,index,rhs,written⟩ := Objects.Assignment.Property.success.mp ok.1
  cases base; cases index
  cases written with
  | normal box next =>
    cases box
    cases next with
    | normal key result =>
      obtain ⟨out,actual,done⟩ := result
      exact ⟨state,_,_,out,rhs,key,actual,done⟩
end JsProof.Test262.AssignmentProperty
