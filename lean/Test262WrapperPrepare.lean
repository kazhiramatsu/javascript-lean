import Test262WrapperState

/-! The descriptors in these Scripts are pure literals with one supplied
field. Apply the resulting partial descriptor to the actual prototype
and retain all unspecified attributes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects

def exoticKey := SymbolPrototype.Member.toPrimitive.key

def getterFields (f : Field) : Objects.Properties.Fields :=
  {getter := some (some f.getter)}

def exoticFields (isNull : Bool) : Objects.Properties.Fields :=
  {value := some (.primitive (if isNull then .null else .undef))}

inductive Edit where
  | install (field : Field) (body : Body)
  | reassign (field : Field) (body : Body)
  | overrideExotic (isNull : Bool)
  | deleteExotic
  deriving Repr, Lean.ToExpr

def define (h : World) (family : Family) (key : Key) (fields : Objects.Properties.Fields) :
    Option World := do
  let (.normal (.object i),t) ← Objects.Properties.applyOne .object h family.proto key fields | none
  if i = family.proto then return t else none

theorem defined (ok : define h family key fields = some t) :
    Objects.Properties.Applies .object h family.proto key fields (.normal (.object family.proto),t) := by
  obtain ⟨⟨res,u⟩,done,after⟩ := Assign.bind_some_iff.mp ok
  cases res with
  | normal v =>
    cases v with
    | object =>
      dsimp only at after
      split at after
      next yes => cases yes;cases after;exact Objects.Properties.applyOne_iff.mp done
      next => cases after
    | _ => cases after
  | _ => cases after

def edit (family : Family) (h : World) : Edit → Option World
  | .install f b => do
    let o ← h.node family.proto
    guard (o.own f.key = some (.data (.object (f.original family)) true false true))
    return replace (← define h family f.key (getterFields f)) f b
  | .reassign f b => some (replace h f b)
  | .overrideExotic n =>
    if family = .symbol then define h family exoticKey (exoticFields n) else none
  | .deleteExotic => do
    guard (family = .symbol)
    let (.normal true,t) ← Test262.Properties.delete h family.proto exoticKey | none
    return t

inductive Edited (family : Family) (h : World) : Edit → World → Prop where
  | install : h.node family.proto = some o →
      o.own f.key = some (.data (.object (f.original family)) true false true) →
      Objects.Properties.Applies .object h family.proto f.key (getterFields f)
        (.normal (.object family.proto),t) → Edited family h (.install f b) (replace t f b)
  | reassign : Edited family h (.reassign f b) (replace h f b)
  | overrideExotic : family = .symbol →
      Objects.Properties.Applies .object h family.proto exoticKey (exoticFields n)
        (.normal (.object family.proto),t) → Edited family h (.overrideExotic n) t
  | deleteExotic : family = .symbol →
      Test262.Properties.delete h family.proto exoticKey = some (.normal true,t) →
      Edited family h .deleteExotic t

theorem edit_sound (ok : edit family h e = some t) : Edited family h e t := by
  cases e with
  | install f b =>
    rw [edit] at ok
    obtain ⟨o,slot,after⟩ := Assign.bind_some_iff.mp ok
    rw [guard] at after
    split at after
    next yes =>
      dsimp only [Bind.bind,Option.bind] at after
      cases change : define h family f.key (getterFields f) with
      | none => rw [change] at after;cases after
      | some u => rw [change] at after;cases after;exact .install slot yes (defined change)
    next => cases after
  | reassign => cases ok;exact .reassign
  | overrideExotic =>
    rw [edit] at ok
    split at ok
    next yes => exact .overrideExotic yes (defined ok)
    next => cases ok
  | deleteExotic =>
    rw [edit,guard] at ok
    split at ok
    next yes =>
      obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨res,u⟩,hit,last⟩ := Assign.bind_some_iff.mp after
      cases res with
      | normal b => cases b <;> cases last;exact .deleteExotic yes hit
      | _ => cases last
    next => cases ok

theorem installed (ok : Edited family h (.install f b) t) :
    provider t f = b ∧ ∃ before after,
      h.node family.proto = some before ∧ t.node family.proto = some after ∧
      after.own f.key = some (.accessor (some f.getter) none false true) ∧
      ∀ k, k ≠ f.key → after.own k = before.own k := by
  cases ok with
  | install slot old done =>
    obtain ⟨before,after,node,applied,updatedNode,_⟩ := Objects.Properties.Applies.success done
    cases Option.some.inj (slot.symm.trans node)
    refine ⟨(updated _ _ _).1,_,after,node,?_,?_,applied.frame.2.2⟩
    · exact updatedNode
    obtain ⟨next,valid,hit⟩ := applied.result
    rw [old] at valid
    have checked := Objects.Properties.validate_iff.mpr valid
    have same : Descriptor.accessor (some f.getter) none false true = next :=
      Option.some.inj checked
    rw [same];exact hit

def realm (x : Subject) : Boxing.Realm Store where
  objectPrototype := PrimitiveHome.address .current .objectProto
  wrapperPrototype _ := some x.family.proto
  remember state id _ := {state with active := some (id,x)}

def withBox (h : World) (x : Subject) : World :=
  ⟨h.nodes ++ [{prototype := some x.family.proto}],{h.extra with active := some (h.nodes.length,x)}⟩

theorem boxed (h : World) (x : Subject) :
    Boxing.Executes (realm x) h .call (x.value h.nodes.length)
      ⟨.normal h.nodes.length,withBox h x,[.box (x.value h.nodes.length) (.normal h.nodes.length)]⟩ := by
  apply Boxing.run_iff.mp
  cases x <;> rfl

theorem fresh (h : World) (x : Subject) :
    h.node h.nodes.length = none ∧
    (withBox h x).node h.nodes.length = some {prototype := some x.family.proto} ∧
    (withBox h x).extra.active = some (h.nodes.length,x) :=
  ⟨h.allocate_fresh {prototype := some x.family.proto},h.node_allocate _,rfl⟩

end JsProof.Test262.Wrappers
