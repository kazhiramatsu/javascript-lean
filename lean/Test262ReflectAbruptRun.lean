import Test262ReflectAbruptCall

/-! Every assertion runs in the realm left by the previous statement.
TypeError and Test262Error are distinct. Producing an unsupported
result or an unexpected normal return never satisfies assert.throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open Objects

theorem handles_iff {expected : Expected} {out : Reply} {h : Store} :
    handles expected out = some h ↔ Caught expected out h := by
  refine ⟨handled,?_⟩
  rintro ⟨ok,raised⟩
  cases expected with
  | typeError =>
    cases raised
    exact DescriptorScripts.guard_then.mpr ⟨(Bool.not_eq_true' _).mpr ok,rfl⟩
  | testError =>
    obtain ⟨i,o,rfl,found,proto⟩ := raised
    refine DescriptorScripts.guard_then.mpr ⟨(Bool.not_eq_true' _).mpr ok,?_⟩
    exact Assign.bind_some_iff.mpr ⟨o,found,
      DescriptorScripts.guard_then.mpr ⟨decide_eq_true proto,rfl⟩⟩

theorem tested_iff {expected : Expected} {h t : Store} {m : Reflection.Method}
    {args : List Argument} : test h expected m args = some t ↔ Tested h expected m args t := by
  refine ⟨tested,?_⟩
  rintro ⟨target,vs,s,out,evaluated,allowed,executed,caught⟩
  exact Assign.bind_some_iff.mpr ⟨_,evaluated_iff.mpr evaluated,DescriptorScripts.guard_then.mpr
    ⟨allowed,Assign.bind_some_iff.mpr ⟨out,Reflection.run_iff.mpr executed,handles_iff.mpr caught⟩⟩⟩

def step (h : Store) : Statement → Option Store
  | .declare x spec => make h x spec
  | .accessor x k b => define h x k b
  | .check e m xs => test h e m xs

def Step (h : Store) (stmt : Statement) (t : Store) : Prop :=
  match stmt with
  | .declare x spec => make h x spec = some t
  | .accessor x k b => define h x k b = some t
  | .check e m xs => Tested h e m xs t

theorem step_iff {h t : Store} {stmt : Statement} : step h stmt = some t ↔ Step h stmt t := by
  cases stmt with
  | check => exact tested_iff
  | _ => exact Iff.rfl

def observation : Statement → Bool
  | .check .. => true
  | _ => false

def run : Store → List Statement → Option Store
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : Store → List Statement → Store → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : Store} {p : List Statement} :
    run h p = some t ↔ Steps h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ReflectAbrupt
