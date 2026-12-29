import Test262BoundIntrinsicObserve

/-! Acceptance proves every Date result string and both Script modes.
The bound wrapper's identity and stored arguments are independent of
the clock. No array holes or host-specific rendering are inspected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open Objects
open ObjectBox (World)
open DescriptorScripts (Modes V)
open Values (Text)

def observation : Action → Bool
  | .put .. => false
  | _ => true

def permitted (p : Program) : Bool :=
  p.actions.any observation && (p.builtin != .date || typeOnly p.actions)

def execute (clock : Text) (p : Program) : Option World := do
  let (.normal v,h) ← invoke clock p | none
  run v h p.actions

def Executed (clock : Text) (p : Program) (t : World) :=
  ∃ v h, Invoked clock (installed p).2 (arguments p) p.builtin v h ∧
    Steps v h p.actions t

theorem execute_iff {clock : Text} {p : Program} {t : World} :
    execute clock p = some t ↔ Executed clock p t := by
  constructor
  · intro ok
    obtain ⟨⟨c,h⟩,inv,done⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal v => exact ⟨v,h,invoked_iff.mp inv,run_iff.mp done⟩
    | _ => cases done
  · rintro ⟨v,h,inv,done⟩
    exact Assign.bind_some_iff.mpr ⟨(.normal v,h),invoked_iff.mpr inv,run_iff.mpr done⟩

theorem clock_irrelevant (p : Program) (s t : Text) (ok : permitted p = true) :
    execute s p = execute t p := by
  obtain ⟨b,self,pre,post,actions⟩ := p
  cases b with
  | date =>
    have allowed : typeOnly actions = true := (Bool.and_eq_true_iff.mp ok).2
    exact text_irrelevant s t (installed ⟨.date,self,pre,post,actions⟩).2 actions allowed
  | _ => rfl

def check (_ : Modes) (helper : Bool) : List Program → Bool
  | [p] => (!helper && permitted p) && (execute [] p).isSome
  | _ => false

def Verified (helper : Bool) (ps : List Program) : Prop :=
  ∃ p, ps = [p] ∧ (!helper && permitted p) = true ∧ ∃ t, ∀ clock, Executed clock p t

theorem check_iff {m : Modes} {helper : Bool} {ps : List Program} :
    check m helper ps = true ↔ Verified helper ps := by
  constructor
  · intro ok
    match ps with
    | [p] =>
      obtain ⟨permitted,built⟩ := Bool.and_eq_true_iff.mp ok
      cases result : execute [] p with
      | none => rw [result] at built;cases built
      | some t =>
        refine ⟨p,rfl,permitted,t,fun clock => execute_iff.mp ?_⟩
        rw [clock_irrelevant p clock [] (Bool.and_eq_true_iff.mp permitted).2,result]
    | [] | _::_::_ => cases ok
  · rintro ⟨p,rfl,permit,t,executed⟩
    rw [check,execute_iff.mpr (executed []),permit]
    rfl

end JsProof.Test262.BoundIntrinsic
