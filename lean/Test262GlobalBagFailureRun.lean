import Test262GlobalBagFailureBuild

/-!
The Boolean flag is an enumerable property whose value cannot be
converted to a descriptor. It precedes the new getter in own-key
order. No getter call or target write is needed to pass this test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.GlobalBagFailure
open Objects Values
open ObjectPrototypeCall (Store errors)
open Objects.Properties (extract DefinesMany)
open Objects.Properties.DescriptorPrefix (Quiet no_commit)
open TopLevel (varProperty)

def before (p : Program) := emitted.map Prod.fst ++ [p.source,p.target]

def quiet (h : Store) (k : Key) : Bool :=
  match extract hooks 4 h 7 k with
  | some (.normal _,t) => decide (t = h)
  | _ => false

theorem quiet_prefix {ks : List Key} {h : Store} (ok : ks.all (quiet h) = true) :
    Quiet hooks 4 h 7 ks := by
  induction ks with
  | nil => intro k mem;cases mem
  | cons k ks ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x mem
    cases mem with
    | head =>
      unfold quiet at head
      cases got : extract hooks 4 h 7 k with
      | none => rw [got] at head;cases head
      | some p =>
        obtain ⟨r,t⟩ := p
        rw [got] at head
        cases r with
        | normal d =>
          have eq : t = h := of_decide_eq_true head
          exact ⟨d,by rw [eq]⟩
        | _ => cases head
    | tail _ old => exact ih tail x old

def blocked (p : Program) (h : Store) : Option Bool := do
  let o ← h.node 7
  return decide (o.ownKeys = before p ++ [p.flag,p.prop]) &&
    (before p).all (quiet h) &&
    decide (o.own p.flag = some (varProperty (flag false))) &&
    decide (o.own p.prop = some (.accessor (some 9) none true true))

def Blocked (p : Program) (h : Store) : Prop :=
  ∃ o, h.node 7 = some o ∧ o.ownKeys = before p ++ [p.flag,p.prop] ∧
    Quiet hooks 4 h 7 (before p) ∧
    o.own p.flag = some (varProperty (flag false)) ∧
    o.own p.prop = some (.accessor (some 9) none true true) ∧
    DefinesMany hooks h 4 8 7 (.typeError,h)

theorem failed {p h} (ok : blocked p h = some true) : Blocked p h := by
  obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨step,attr⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
  obtain ⟨step,val⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨order,rest⟩ := Bool.and_eq_true_iff.mp step
  have hit : o.own p.flag = some (varProperty (flag false)) := of_decide_eq_true val
  have names := of_decide_eq_true order
  have live := quiet_prefix rest
  exact ⟨o,node,names,live,hit,of_decide_eq_true attr,no_commit node names live hit 8⟩

def error : Object := {prototype := some 6}

def observe (p : Program) : Option Bool := do
  let h ← prepare p
  let .true ← blocked p h | none
  let (i,t) := h.allocate error
  guard (decide (HasInstance.run errors t (.object 5) (.object i) = some (.normal true,t)))
  let u ← GlobalVar.write 7 t p.flag (flag false) (flag true)
  let (.normal true,z) ← Deletion.remove u 7 p.prop | none
  let o ← z.node 7
  return decide (o.own p.flag = some (varProperty (flag p.expected)))

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) : Prop :=
  ∃ h i t u z o, Prepared p h ∧ Blocked p h ∧
    h.allocate error = (i,t) ∧ HasInstance.ResultOf errors t (.object 5) (.object i) (.normal true,t) ∧
    (∀ strict, GlobalVar.Assigned 7 hooks.call strict t p.flag (flag false) (flag true) u) ∧
    Deletion.Removed u 7 p.prop (.normal true,z) ∧ z.node 7 = some o ∧ o.own p.prop = none ∧
    o.own p.flag = some (varProperty (flag p.expected)) ∧
    Get hooks.call z 7 p.flag (.object 7) 1 (.normal (flag p.expected),z)

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some true := of_decide_eq_true ok
  unfold observe at result
  obtain ⟨h,setup,step⟩ := Assign.bind_some_iff.mp result
  obtain ⟨b,stop,step⟩ := Assign.bind_some_iff.mp step
  cases b with
  | false => cases step
  | true =>
    obtain ⟨caught,step⟩ := DescriptorScripts.guard_then.mp step
    obtain ⟨u,assigned,step⟩ := Assign.bind_some_iff.mp step
    obtain ⟨⟨v,z⟩,deleted,step⟩ := Assign.bind_some_iff.mp step
    cases v with
    | normal b =>
      cases b with
      | false => cases step
      | true =>
        obtain ⟨o,node,last⟩ := Assign.bind_some_iff.mp step
        have removed := Deletion.remove_iff.mp deleted
        obtain ⟨_,_,_,found,gone,_⟩ := removed.gone
        rw [node] at found
        cases found
        have own : o.own p.flag = some (varProperty (flag p.expected)) :=
          of_decide_eq_true (Option.some.inj last)
        exact ⟨h,_,_,u,z,o,prepared setup,failed stop,rfl,
          HasInstance.run_iff.mp (of_decide_eq_true caught),
          GlobalVar.assigned hooks.call assigned,removed,node,gone,own,⟨_,.own node own,.data⟩⟩
    | _ => cases step

end JsProof.Test262.GlobalBagFailure
