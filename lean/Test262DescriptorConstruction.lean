import Test262DescriptorSteps

/-! Construction with a local empty function. Each call looks up
the current value of the prototype slot. The slot can be shared with
future instances, while an earlier instance retains its own prototype.
The normal and caught branches keep all changes to the store. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts
open Objects Values

variable {h t : Store} {name : String} {f parent : ObjectId} {body : Body}
  {v : V} {a : Action} {strict helper : Bool}

theorem function_iff :
    localFunction h name = some (f,body) ↔
      lookup h name = some (.object f) ∧ functionAt h f = some body := by
  rw [localFunction]
  constructor
  · intro ok
    obtain ⟨x,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | object i =>
      change (do return (i,← functionAt h i)) = some (f,body) at rest
      obtain ⟨b,code,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨read,code⟩
    | _ => cases rest
  · rintro ⟨read,code⟩
    rw [read]
    change (do return (f,← functionAt h f)) = some (f,body)
    rw [code]
    rfl

theorem call_iff :
    eval h (.call name) = some (.normal v,t) ↔
      ∃ f b, lookup h name = some (.object f) ∧ functionAt h f = some b ∧
        runBody h [] b = some (v,t) := by
  rw [eval,callNamed]
  constructor
  · intro ok
    obtain ⟨⟨i,b⟩,fn,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨x,u⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨i,b,(function_iff.mp fn).1,(function_iff.mp fn).2,ran⟩
  · rintro ⟨i,b,ref,code,ran⟩
    exact Assign.bind_some_iff.mpr ⟨(i,b),function_iff.mpr ⟨ref,code⟩,
      Assign.bind_some_iff.mpr ⟨(v,t),ran,rfl⟩⟩

def ParentOf (h : Store) (v : V) (parent : ObjectId) : Prop :=
  match v with
  | .object i => ordinary h i = true ∧ parent = i
  | _ => parent = root

def Constructor (h : Store) (name : String) (parent : ObjectId) : Prop :=
  ∃ i fn raw w e c, lookup h name = some (.object i) ∧ functionAt h i = some .empty ∧
    h.node i = some fn ∧ fn.own prototypeKey = some (.data raw w e c) ∧ ParentOf h raw parent

theorem constructor_iff {out : Outcome State V} :
    eval h (.instance name) = some out ↔
    ∃ parent, Constructor h name parent ∧ out = allocate h { prototype := some parent } := by
  rw [eval,construct]
  constructor
  · intro ok
    obtain ⟨⟨i,b⟩,fn,next⟩ := Assign.bind_some_iff.mp ok
    cases b with
    | empty =>
      obtain ⟨obj,hit,rest⟩ := Assign.bind_some_iff.mp next
      obtain ⟨d,slot,result⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨read,code⟩ := function_iff.mp fn
      cases d with
      | data raw w e c =>
        cases raw with
        | object j =>
          obtain ⟨good,eq⟩ := guard_then.mp result
          cases eq
          exact ⟨j,⟨i,obj,_,w,e,c,read,code,hit,slot,good,rfl⟩,rfl⟩
        | primitive | symbol =>
          cases result
          exact ⟨root,⟨i,obj,_,w,e,c,read,code,hit,slot,rfl⟩,rfl⟩
      | accessor => cases result
    | _ => cases next
  · rintro ⟨p,⟨i,obj,raw,w,e,c,read,code,hit,slot,parent⟩,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨(i,.empty),function_iff.mpr ⟨read,code⟩,?_⟩
    refine Assign.bind_some_iff.mpr ⟨obj,hit,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,slot,?_⟩
    cases raw with
    | primitive | symbol => change p = root at parent; cases parent; rfl
    | object j =>
      obtain ⟨ok,rfl⟩ := parent
      exact guard_then.mpr ⟨ok,rfl⟩

theorem instance_identity (ok : eval h (.instance name) = some (.normal v,t)) :
    ∃ i p, v = .object i ∧ Constructor h name p ∧ h.node i = none ∧
      t.node i = some { prototype := some p } ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  obtain ⟨p,fromSlot,eq⟩ := constructor_iff.mp ok
  cases eq
  let fresh : Object := { prototype := some p }
  exact ⟨_,p,rfl,fromSlot,h.allocate_fresh fresh,h.node_allocate fresh,
    fun _ _ old => Heap.allocate_preserves old fresh⟩

theorem protected_required :
    step strict helper h (.caught true a) = some t ↔
      perform strict h a = some (.typeError,t) ∧ t.extra.invalid = false := by
  rw [step_iff,Acts,StatementRule,Protected]
  exact ⟨fun h => ⟨h.1.resolve_right (fun contra => by cases contra.1),h.2⟩,
    fun h => ⟨.inl h.1,h.2⟩⟩

theorem protected_optional :
    step strict helper h (.caught false a) = some t ↔
      (perform strict h a = some (.typeError,t) ∨
        ∃ v, perform strict h a = some (.normal v,t)) ∧ t.extra.invalid = false := by
  rw [step_iff,Acts,StatementRule,Protected]
  constructor
  · rintro ⟨error|⟨_,normal⟩,valid⟩
    · exact ⟨.inl error,valid⟩
    · exact ⟨.inr normal,valid⟩
  · rintro ⟨error|normal,valid⟩
    · exact ⟨.inl error,valid⟩
    · exact ⟨.inr ⟨rfl,normal⟩,valid⟩

end JsProof.Test262.DescriptorScripts
