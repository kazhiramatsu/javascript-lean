import ObjectArrayJoinTrace

/-! The executable call and full, fuel-independent execution relation.
A normal return justifies all element reads in increasing index order.
A throw carries its post-state, including conversion side effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayJoin
open Values

variable {S : Type}

def invoke (ops : Ops S) (h : Heap S) (receiver separator : Value) (fuel : Nat) :
    Option (Outcome S Text) :=
  (prepare ops h receiver separator).bind fun setup =>
    Outcome.bind setup fun p t => scan ops p t 0 [] fuel

inductive Executes (ops : Ops S) (h : Heap S) (receiver separator : Value) :
    Outcome S Text → Nat → Prop
  | typeError : prepare ops h receiver separator = some (.typeError,t) →
      Executes ops h receiver separator (.typeError,t) 0
  | thrown : prepare ops h receiver separator = some (.throwValue e,t) →
      Executes ops h receiver separator (.throwValue e,t) 0
  | ready : prepare ops h receiver separator = some (.normal p,t) →
      Visits ops p t 0 [] out n → Executes ops h receiver separator out n

variable {ops : Ops S} {h t : Heap S} {receiver separator : Value} {work fuel other : Nat}
  {s : Text} {out result : Outcome S Text}

theorem invoke_iff : invoke ops h receiver separator fuel = some out ↔
    ∃ work, Executes ops h receiver separator out work ∧ work ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨⟨setup,current⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    cases setup with
    | typeError => cases rest; exact ⟨0,.typeError start,Nat.zero_le _⟩
    | throwValue => cases rest; exact ⟨0,.thrown start,Nat.zero_le _⟩
    | normal p =>
      obtain ⟨cost,steps,room⟩ := scan_iff.mp rest
      exact ⟨cost,.ready start steps,room⟩
  · rintro ⟨cost,ran,room⟩
    cases ran with
    | typeError start | thrown start => rw [invoke,start]; rfl
    | ready start steps => rw [invoke,start]; exact steps.run room

theorem Executes.deterministic (a : Executes ops h receiver separator out work)
    (b : Executes ops h receiver separator result other) : out = result :=
  Option.some.inj ((invoke_iff.mpr ⟨_,a,Nat.le_add_right _ other⟩).symm.trans
    (invoke_iff.mpr ⟨_,b,Nat.le_add_left _ work⟩))

theorem normal_result (ran : Executes ops h receiver separator (.normal s,t) work) :
    ∃ plan start units,
      prepare ops h receiver separator = some (.normal plan,start) ∧
      Picks ops plan.source start 0 units t ∧ units.length = plan.length ∧ work = plan.length ∧
      s = render plan.separator 0 [] units := by
  cases ran with
  | ready start steps =>
    obtain ⟨units,order,cost,answer⟩ := steps.parts
    have all := normal_count steps
    rw [Nat.sub_zero] at all
    exact ⟨_,_,units,start,order,cost.trans all,all,answer⟩

inductive SameFailure {α β : Type} : Outcome S α → Outcome S β → Prop where
  | typeError : SameFailure (.typeError,current) (.typeError,current)
  | thrown : SameFailure (.throwValue e,current) (.throwValue e,current)

theorem Executes.abrupt (ran : Executes ops h receiver separator out work) (bad : Abrupt out) :
    (work = 0 ∧ ∃ failure, prepare ops h receiver separator = some failure ∧
      SameFailure failure out) ∨
    ∃ plan start current units,
      prepare ops h receiver separator = some (.normal plan,start) ∧
      Picks ops plan.source start 0 units current ∧ units.length < plan.length ∧
      work = units.length+1 ∧ read ops current plan.source units.length = some out := by
  cases ran with
  | typeError failed => exact .inl ⟨rfl,_,failed,.typeError⟩
  | thrown failed => exact .inl ⟨rfl,_,failed,.thrown⟩
  | ready prepared visits =>
    obtain ⟨units,current,picks,cost,boundary,error⟩ := visits.interrupted bad
    rw [Nat.zero_add] at boundary error
    exact .inr ⟨_,_,current,units,prepared,picks,boundary,cost,error⟩

theorem every_budget (ok : invoke ops h receiver separator fuel = some out)
    (enough : fuel ≤ other) : invoke ops h receiver separator other = some out := by
  obtain ⟨cost,ran,room⟩ := invoke_iff.mp ok
  exact invoke_iff.mpr ⟨cost,ran,Nat.le_trans room enough⟩

theorem null_receiver : invoke ops h (.primitive .null) separator fuel = some (.typeError,h) := rfl
theorem undefined_receiver : invoke ops h .undef separator fuel = some (.typeError,h) := rfl

end JsProof.Objects.ArrayJoin
