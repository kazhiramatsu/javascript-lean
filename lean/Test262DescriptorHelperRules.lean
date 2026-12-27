import Test262DescriptorSteps
import ObjectArgumentsMap

/-! State and evaluation order for standalone property checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

variable {h t : Store} {i : ObjectId} {k read : Key} {value : Option V}
  {had flag : Bool} {op : Probe} {obj key arg : Expr} {extra : Option Expr}

def Probed (h : Store) (op : Probe) (obj key arg : Expr) (extra : Option Expr) (t : Store) : Prop :=
  ∃ v a name b param c supplied u,
    eval h obj = some (.normal v,a) ∧ eval a key = some (.normal name,b) ∧
    eval b arg = some (.normal param,c) ∧ optionalArgument c extra = some (supplied,u) ∧
    inspectProbe op u v name param supplied = some t

theorem probe_iff : runProbe h op obj key arg extra = some t ↔ Probed h op obj key arg extra t := by
  unfold runProbe Probed
  constructor
  · intro ok
    obtain ⟨⟨v,a⟩,target,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨name,b⟩,idx,more⟩ := Assign.bind_some_iff.mp next
    obtain ⟨⟨param,c⟩,third,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨supplied,u⟩,fourth,run⟩ := Assign.bind_some_iff.mp last
    exact ⟨v,a,name,b,param,c,supplied,u,checkValue_iff.mp target,checkValue_iff.mp idx,
      checkValue_iff.mp third,fourth,run⟩
  · rintro ⟨v,a,name,b,param,c,supplied,u,target,idx,third,fourth,run⟩
    exact Assign.bind_some_iff.mpr ⟨(v,a),checkValue_iff.mpr target,
      Assign.bind_some_iff.mpr ⟨(name,b),checkValue_iff.mpr idx,
      Assign.bind_some_iff.mpr ⟨(param,c),checkValue_iff.mpr third,
      Assign.bind_some_iff.mpr ⟨(supplied,u),fourth,run⟩⟩⟩⟩

theorem step_probe {strict helper : Bool} :
    step strict helper h (.probe op obj key arg extra) = some t ↔
      (helper = true ∧ Probed h op obj key arg extra t) ∧ t.extra.invalid = false := by
  rw [step_iff,Acts,StatementRule,probe_iff]

def Readback (h : Store) (i : ObjectId) (k read : Key) (had : Bool)
    (value : Option V) (flag : Bool) (t : Store) : Prop :=
  ∃ old a proposed b seen c, readKey h i k = some (old,a) ∧
    trialValue a i k old value = some proposed ∧ tryWrite a i k proposed = some b ∧
    readKey b i read = some (seen,c) ∧ Test262.Properties.same seen proposed = flag ∧
    (if flag then undoWrite c i k had old = some t else t = c)

theorem readback_iff :
    writeCheck h i k read had value = some (flag,t) ↔ Readback h i k read had value flag t := by
  unfold writeCheck Readback
  constructor
  · intro ok
    obtain ⟨⟨old,a⟩,getOld,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨proposed,choose,more⟩ := Assign.bind_some_iff.mp next
    obtain ⟨b,put,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨seen,c⟩,getNew,check⟩ := Assign.bind_some_iff.mp last
    change (if Test262.Properties.same seen proposed then
      (do return (true,← undoWrite c i k had old)) else some (false,c)) = some (flag,t) at check
    refine ⟨old,a,proposed,b,seen,c,getOld,choose,put,getNew,?_⟩
    cases eq : Test262.Properties.same seen proposed with
    | false =>
      rw [eq] at check
      cases check
      exact ⟨rfl,rfl⟩
    | true =>
      rw [eq] at check
      obtain ⟨u,undone,done⟩ := Assign.bind_some_iff.mp check
      cases done
      exact ⟨rfl,undone⟩
  · rintro ⟨old,a,proposed,b,seen,c,getOld,choose,put,getNew,result,undo⟩
    refine Assign.bind_some_iff.mpr ⟨(old,a),getOld,Assign.bind_some_iff.mpr ⟨proposed,choose,
      Assign.bind_some_iff.mpr ⟨b,put,Assign.bind_some_iff.mpr ⟨(seen,c),getNew,?_⟩⟩⟩⟩
    change (if Test262.Properties.same seen proposed then
      (do return (true,← undoWrite c i k had old)) else some (false,c)) = some (flag,t)
    rw [result]
    cases flag
    · change t = c at undo
      cases undo
      rfl
    · exact Assign.bind_some_iff.mpr ⟨t,undo,rfl⟩

theorem use_explicit (h : Store) (i : ObjectId) (k : Key) (old v : V) :
    trialValue h i k old (some v) = some v := rfl

theorem fresh_arguments (h : Store) (args : List V) (ok : actuals h args = some (.normal (.object i),t)) :
    t.extra.argumentObjects.contains i = true ∧ h.node i = none ∧
    t.node i = some (Arguments.visible root args) ∧
    ∀ j o, h.node j = some o → t.node j = some o := by
  unfold actuals at ok
  unfold guard at ok
  split at ok
  case isFalse => cases ok
  cases ok
  let o := Arguments.visible root args
  refine ⟨?_,h.allocate_fresh o,h.node_allocate o,fun _ _ old => Heap.allocate_preserves old o⟩
  change (h.nodes.length :: h.extra.argumentObjects).contains h.nodes.length = true
  rw [List.contains_cons,Bool.or_eq_true]
  exact .inl (Nat.beq_refl _)

end JsProof.Test262.DescriptorScripts
