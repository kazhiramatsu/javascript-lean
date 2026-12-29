import Test262ErrorCreateCopyRun

/-! Each layout is checked against its own history. The standard
conclusion can be projected without making any host assumption about
stack. The hidden extension branches have identical asserted results. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorCreateCopy
open Objects Values
open EnumerateOwnFlag (fresh)
open ErrorReceiverBag (key handler origin initial)

def Witness (p : Program) (l : Layout) : Prop :=
  ∃ h u parent m i t o,
    OwnNames.Passed arrays (update p) (start p l) 17 h ∧ Added p h u ∧
    u.allocate fresh = (parent,m) ∧
    Creation.Creates (handler 20) m (some parent) (some 17) (.normal (.object i),t) ∧
    t.node i = some o ∧
    Get ArraySize.inert t i (key "hasOwnProperty") (.object i) 4 (.normal (.object 18),t) ∧
    o.prototype = some parent ∧ (o.own p.k).isSome = p.owned ∧
    o.own p.k = some p.kind.entry ∧ o.own (key "stack") = none ∧
    o.own (key "message") = none ∧ t.extra = p.kind.log l

theorem witnessed {p l} (ok : checkAt p l = true) : Witness p l := by
  unfold checkAt at ok
  have result := of_decide_eq_true ok
  unfold observe at result
  obtain ⟨h,names,result⟩ := Assign.bind_some_iff.mp result
  obtain ⟨u,attach,result⟩ := Assign.bind_some_iff.mp result
  obtain ⟨⟨x,t⟩,created,result⟩ := Assign.bind_some_iff.mp result
  cases x with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp result
      obtain ⟨checks,log⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
      obtain ⟨checks,msg⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨checks,stack⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨checks,own⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨checks,asserted⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨look,prototype⟩ := Bool.and_eq_true_iff.mp checks
      exact ⟨h,u,_,_,i,t,o,prepared names,added attach,rfl,
        Creation.run_iff.mp created,node,⟨_,search_iff.mpr (of_decide_eq_true look),.data⟩,
        of_decide_eq_true prototype,of_decide_eq_true asserted,of_decide_eq_true own,
        of_decide_eq_true stack,of_decide_eq_true msg,of_decide_eq_true log⟩
    | _ => cases result
  | _ => cases result

def Verified (p : Program) :=
  initial.invoke "Error" true (.given p.message) = some (.object 17,origin p.message) ∧
    ∀ l, Witness p l

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨ok,af⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,atop⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,df⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨base,dtop⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(ErrorReceiverBag.created p.message).1,?_⟩
  intro l
  cases l with
  | ordinary => exact witnessed base
  | data first => cases first with
    | false => exact witnessed df
    | true => exact witnessed dtop
  | accessor first => cases first with
    | false => exact witnessed af
    | true => exact witnessed atop

end JsProof.Test262.ErrorCreateCopy
