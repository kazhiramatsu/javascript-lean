import Test262NumberRangeArithmetic

set_option backward.match.sparseCases false
namespace JsProof.Test262.NumberRange
open NumberSurface (Constant)
open Values (Number Text)
open Objects.Assign (bind_some_iff)

inductive Tail where
  | properties (w e c : Bool)
  | division (tag : Text) (d expected : Bound)
  deriving Repr, Lean.ToExpr

structure Program where
  subject : Constant
  lower : Bound
  upper : Bound
  tail : Tail
  deriving Repr, Lean.ToExpr

def Tail.check (k : Constant) (helper : Bool) : Tail → Option Bool
  | .properties w e c =>
    some (decide (helper = true ∧ w = false ∧ e = false ∧ c = false ∧ k.explicitTrial = false))
  | .division tag d result => do
    let den ← d.read
    let x ← divide k.value den
    let answer ← result.read
    return decide (helper = false ∧ tag = Assignments.ascii "number" ∧ x = answer)

def Tail.Verified (k : Constant) (helper : Bool) : Tail → Prop
  | .properties w e c =>
    helper = true ∧ w = false ∧ e = false ∧ c = false ∧ k.explicitTrial = false ∧
      NumberSurface.Inspected k
  | .division tag d result =>
    helper = false ∧ tag = Assignments.ascii "number" ∧
      ∃ den x, d.Means den ∧ Quotient k.value den x ∧ result.Means x

theorem tail_iff {t : Tail} {k : Constant} {h : Bool} :
    Tail.check k h t = some true ↔ Tail.Verified k h t := by
  cases t with
  | properties w e c =>
    constructor
    · intro ok
      obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true (Option.some.inj ok)
      exact ⟨a,b,c,d,e,NumberSurface.inspected k⟩
    · rintro ⟨a,b,c,d,e,_⟩
      exact congrArg some (decide_eq_true ⟨a,b,c,d,e⟩)
  | division tag d r =>
    constructor
    · intro ok
      obtain ⟨den,x,ok⟩ := bind_some_iff.mp ok
      obtain ⟨q,y,ok⟩ := bind_some_iff.mp ok
      obtain ⟨wanted,z,ok⟩ := bind_some_iff.mp ok
      obtain ⟨a,b,rfl⟩ := of_decide_eq_true (Option.some.inj ok)
      exact ⟨a,b,den,_,observed.mp x,divide_iff.mp y,observed.mp z⟩
    · rintro ⟨a,b,den,q,x,y,z⟩
      exact bind_some_iff.mpr ⟨den,observed.mpr x,bind_some_iff.mpr
        ⟨q,divide_iff.mpr y,bind_some_iff.mpr ⟨q,observed.mpr z,
        congrArg some (decide_eq_true ⟨a,b,rfl⟩)⟩⟩⟩

def run (helper : Bool) (p : Program) : Option Bool := do
  let x ← p.lower.read
  let y ← p.upper.read
  let ok ← Tail.check p.subject helper p.tail
  return x.lt p.subject.value && p.subject.value.lt y && ok

def check (_ : DescriptorScripts.Modes) (helper : Bool) (p : Program) :=
  decide (run helper p = some true)

def Verified (helper : Bool) (p : Program) :=
  Reads p.subject ∧
  (∃ x y, p.lower.Means x ∧ p.upper.Means y ∧
    x.lt p.subject.value = true ∧ p.subject.value.lt y = true) ∧
  Tail.Verified p.subject helper p.tail

theorem verified {m : DescriptorScripts.Modes} {h : Bool} {p : Program}
    (ok : check m h p = true) : Verified h p := by
  obtain ⟨x,a,rest⟩ := bind_some_iff.mp (show run h p = some true from of_decide_eq_true ok)
  obtain ⟨y,b,rest⟩ := bind_some_iff.mp rest
  obtain ⟨c,t,yes⟩ := bind_some_iff.mp rest
  obtain ⟨lt,rfl⟩ := Bool.and_eq_true_iff.mp (Option.some.inj yes)
  exact ⟨NumberSurface.readable _,⟨x,y,observed.mp a,observed.mp b,
    Bool.and_eq_true_iff.mp lt⟩,tail_iff.mp t⟩

theorem verified_iff {m : DescriptorScripts.Modes} {h : Bool} {p : Program} :
    check m h p = true ↔ Verified h p := by
  refine ⟨verified,?_⟩
  rintro ⟨_,⟨x,y,a,b,l,r⟩,t⟩
  unfold check
  apply decide_eq_true
  exact bind_some_iff.mpr ⟨x,observed.mpr a,bind_some_iff.mpr
    ⟨y,observed.mpr b,bind_some_iff.mpr ⟨true,tail_iff.mpr t,
      congrArg some (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,r⟩,rfl⟩)⟩⟩⟩

end JsProof.Test262.NumberRange
