import Test262UpdateAccessErrors

/-!
Zero formals and no actual arguments imply no parameter-map entry in
either mode. The visible length starts at zero and is checked again
after creating and then updating a concrete index.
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

namespace Args

def source := (ObjectBox.initial.allocate
    (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype []))
def id : ObjectId := source.1
def before : World := source.2
def receiver : V := .object id
def calls : Calls State := CompoundAccess.plain.calls

def actions (strict : Bool) (a : Args) :=
  member strict CompoundAccess.plain (constant receiver) (constant (num a.index))

def emptyMap (strict : Bool) : Option (List Nat) := if strict then none else some []

def linked (strict : Bool) (n : Nat) :=
  ((emptyMap strict).getD []).contains n

def check (strict : Bool) (a : Args) : Option World := do
  guard (!linked strict a.index)
  let k := Assign.indexKey a.index
  let (.normal actual,u) ← CompoundAccess.plain.toKey before (num a.index) | none
  guard (decide (actual = k))
  let (.normal true,h) ← Objects.set calls u id k a.start receiver u.nodes.length | none
  let (.normal _,t) ← Objects.Update.run (a.actions strict) a.op h | none
  let (.normal observed,_) ← Objects.get calls t id k receiver t.nodes.length | none
  guard (decide (observed = a.expected))
  let o ← t.node id
  guard (decide (o.own k = some (.fresh observed)))
  guard (decide (o.own Assign.lengthKey = some (Objects.Arguments.size 0)))
  return t

def Passed (strict : Bool) (a : Args) (t : World) : Prop :=
  let k := Assign.indexKey a.index
  linked strict a.index = false ∧ ∃ u h result after o,
    CompoundAccess.plain.toKey before (num a.index) = some (.normal k,u) ∧
    Objects.Set calls u id k a.start receiver u.nodes.length (.normal true,h) ∧
    Objects.Update.Executes (a.actions strict) a.op h (.normal result,t) ∧
    Get calls t id k receiver t.nodes.length (.normal a.expected,after) ∧
    t.node id = some o ∧ o.own k = some (.fresh a.expected) ∧
    o.own Assign.lengthKey = some (Objects.Arguments.size 0)

theorem initially_empty (n : Nat) (small : n < Arrays.maxLength) :
    ∃ o, before.node id = some o ∧ o.own (Assign.indexKey n) = none ∧
      o.own Assign.lengthKey = some (Objects.Arguments.size 0) :=
  ⟨_,Heap.node_allocate ObjectBox.initial (Objects.Arguments.visible _ []),
    Objects.Arguments.initial_index _ [] n (by decide) small,
    Objects.Arguments.initial_length _ []⟩

theorem no_parameter (strict : Bool) (n : Nat) (x : V) (d : Option Descriptor) :
    (Objects.Arguments.Binding.mk x (linked strict n)).sync d = ⟨x,false⟩ := by
  cases strict <;> exact Objects.Arguments.sync_disabled x d

theorem check_iff {strict : Bool} {a : Args} {t : World} : a.check strict = some t ↔ a.Passed strict t := by
  unfold check Passed
  dsimp only
  constructor
  · intro ok
    obtain ⟨_,_,next⟩ := unpack ok
    obtain ⟨⟨coerced,u⟩,key,next⟩ := unpack next
    cases coerced with
    | normal k =>
      obtain ⟨_,eq,next⟩ := unpack next
      rw [of_decide_eq_true (guarded eq)] at key
      obtain ⟨⟨set,h⟩,written,next⟩ := unpack next
      cases set with
      | normal result =>
        cases result with
        | true =>
          obtain ⟨⟨out,x⟩,ran,next⟩ := unpack next
          cases out with
          | normal v =>
            obtain ⟨⟨read,after⟩,got,next⟩ := unpack next
            cases read with
            | normal observed =>
              obtain ⟨_,matchesValue,next⟩ := unpack next
              obtain ⟨o,node,next⟩ := unpack next
              obtain ⟨_,own,next⟩ := unpack next
              obtain ⟨_,len,done⟩ := unpack next
              cases done
              have equality := of_decide_eq_true (guarded matchesValue)
              have slot := of_decide_eq_true (guarded own)
              rw [equality] at got slot
              have disabled : linked strict a.index = false := by cases strict <;> rfl
              exact ⟨disabled,u,h,v,after,o,key,set_iff.mpr written,
                Objects.Update.run_iff.mp ran,get_iff.mpr got,node,slot,of_decide_eq_true (guarded len)⟩
            | _ => cases next
          | _ => cases next
        | false => cases next
      | _ => cases next
    | _ => cases next
  · rintro ⟨flag,u,h,v,after,o,key,set,ran,get,node,slot,len⟩
    rw [flag]
    exact repack rfl (repack key (repack (CompoundAccess.require_eq rfl)
      (repack (set_iff.mp set) (repack (Objects.Update.run_iff.mpr ran)
        (repack (get_iff.mp get) (repack (CompoundAccess.require_eq rfl)
          (repack node (repack (CompoundAccess.require_eq slot)
            (repack (CompoundAccess.require_eq len) rfl)))))))))

end Args
end JsProof.Test262.UpdateAccess
