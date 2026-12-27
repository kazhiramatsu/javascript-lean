import Test262CompoundAccessErrors

/-!
For each incrementing observation expose the assignment result, the
value read from the source-selected index and the final count. A proof
of a counted conversion also includes both reads in the post-write heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def Observation.Passed (strict : Bool) (h : World) (obj : V) (part : Observation) (t : World) : Prop :=
  (part.plan strict h obj).Executed (.normal part.result,t) ∧
    readAt t obj (indexed part.index) = some part.stored ∧ ObjectBox.lookup t "count" = some part.count

def Repetition.Passed (strict : Bool) (h : World) (part : Repetition) (t : World) : Prop :=
  ∃ obj s x y, part.start h = (obj,s) ∧
    part.first.Passed strict s obj x ∧ assignAt strict x obj part.index part.value = some y ∧
      part.second.Passed strict y obj t

def ConversionTrial.Passed (strict : Bool) (trial : ConversionTrial) (t : World) : Prop :=
  ∃ obj execution result, trial.plan strict = (obj,execution) ∧
    execution.Executed (.normal result,t) ∧ ObjectBox.lookup t "count" = some trial.count ∧
    readAt t obj (some (GeneratorMeta.key "p")) = some trial.stored

variable {strict : Bool} {h t : World} {obj : V}

theorem require_eq {A : Type} {x y : A} [Decidable (x = y)] (ok : x = y) :
    (guard (decide (x = y)) : Option Unit) = some () := by
  rw [decide_eq_true ok]; rfl

theorem observation_iff {part : Observation} :
    part.check strict h obj = some t ↔ part.Passed strict h obj t := by
  rw [Observation.check]
  constructor
  · intro ok
    obtain ⟨⟨value,u⟩,ran,next⟩ := unpack ok
    obtain ⟨_,result,next⟩ := unpack next
    obtain ⟨_,stored,next⟩ := unpack next
    obtain ⟨_,count,done⟩ := unpack next
    cases done
    rw [of_decide_eq_true (guarded result)] at ran
    exact ⟨success_iff.mp ran,of_decide_eq_true (guarded stored),of_decide_eq_true (guarded count)⟩
  · rintro ⟨ran,stored,count⟩
    exact repack (success_iff.mpr ran)
      (repack (require_eq rfl) (repack (require_eq stored) (repack (require_eq count) rfl)))

theorem repetition_iff {part : Repetition} :
    part.check strict h = some t ↔ part.Passed strict h t := by
  rw [Repetition.check]
  constructor
  · intro ok
    obtain ⟨x,one,next⟩ := unpack ok
    obtain ⟨y,assign,two⟩ := unpack next
    exact ⟨_,_,x,y,rfl,observation_iff.mp one,assign,observation_iff.mp two⟩
  · rintro ⟨obj,s,x,y,start,one,assign,two⟩
    rw [start]
    exact repack (observation_iff.mpr one) (repack assign (observation_iff.mpr two))

theorem conversion_iff {trial : ConversionTrial} :
    trial.check strict = some t ↔ trial.Passed strict t := by
  rw [ConversionTrial.check]
  constructor
  · intro ok
    obtain ⟨⟨value,u⟩,ran,next⟩ := unpack ok
    obtain ⟨_,count,next⟩ := unpack next
    obtain ⟨_,stored,done⟩ := unpack next
    cases done
    exact ⟨_,_,value,rfl,success_iff.mp ran,of_decide_eq_true (guarded count),
      of_decide_eq_true (guarded stored)⟩
  · rintro ⟨obj,execution,result,start,ran,count,stored⟩
    rw [start]
    exact repack (success_iff.mpr ran)
      (repack (require_eq count) (repack (require_eq stored) rfl))

theorem checked_binary {trial : ConversionTrial} {op : Objects.Compound.Binary}
    (kind : trial.op = .binary op) (ok : trial.Passed strict t) :
    ∃ base index ops start result keyedBase x rawName y boxedObj boxed property keyed old
        afterGet right afterRight afterOp,
      trial.plan strict = (base,⟨start,assignments strict ops base (constant index)
        (constant trial.rhs),.binary op⟩) ∧
      constant base start = some (.normal keyedBase,x) ∧
      constant index x = some (.normal rawName,y) ∧
      Lineage.coerce ops.realm y keyedBase = some (.normal boxedObj,boxed) ∧
      Objects.Compound.Property.key ops boxed rawName = some (.normal property,keyed) ∧
      Get ops.calls keyed boxedObj property keyedBase keyed.nodes.length (.normal old,afterGet) ∧
      constant trial.rhs afterGet = some (.normal right,afterRight) ∧
      Compound.calculate op afterRight old right = some (.normal result,afterOp) ∧
      Objects.Compound.Property.Written ops strict afterOp (keyedBase,property) result (.normal (),t) ∧
      ObjectBox.lookup t "count" = some trial.count ∧ readAt t base (some (key "p")) = some trial.stored := by
  obtain ⟨base,execution,result,layout,ran,count,stored⟩ := ok
  rw [ConversionTrial.plan,kind] at layout
  cases layout
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,baseRead,keyRead,box,keyed,get,rhs,op,written⟩ :=
    Objects.Compound.Property.same_reference ran
  refine ⟨_,_,_,_,result,_,_,_,_,_,_,_,_,_,_,_,_,_,?_,baseRead,keyRead,
    box,keyed,get,rhs,op,written,count,stored⟩
  rw [ConversionTrial.plan,kind]
  rfl
end JsProof.Test262.CompoundAccess
