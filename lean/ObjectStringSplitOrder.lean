import ObjectStringSplitPlan

/-! Reuse the conversion machine's complete trace. Its normal form
uniquely determines the inputs of the string splitting algorithm.
Failed conversions keep the same exception, events and heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.SplitOrder
open Values (Text Number)

def cap (uint : Number → Nat) : Option Number → Nat
  | none => 4294967295
  | some n => uint n

def needle (sep : Value) (s : Text) := if sep = .undef then none else some s

def output (uint : Number → Nat) (sep : Value) (log : Trace S) :
    Option (Completion (List Text)) :=
  match log.result with
  | .typeError => some .typeError
  | .throwValue e => some (.throwValue e)
  | .normal _ =>
    match log.events with
    | [.text _ (.normal s),.text _ (.normal q)] =>
      some (.normal (Splitting.split s (needle sep q) 4294967295))
    | [.text _ (.normal s),.number _ (.normal x),.text _ (.normal q)] =>
      some (.normal (Splitting.split s (needle sep q) (uint x)))
    | _ => none

def CompletionOf (uint : Number → Nat) (ops : Ops S) (h : Heap S) (r sep lim : Value)
    (log : Trace S) (result : Completion (List Text)) : Prop :=
  match log.result with
  | .typeError => result = .typeError
  | .throwValue e => result = .throwValue e
  | .normal d =>
    ∃ s t n u q fields, toText ops h r = some (.normal s,t) ∧ Numeric ops t lim n u ∧
      toText ops u sep = some (.normal q,log.heap) ∧ d = .text q ∧
      log.events = .text r (.normal s) :: (event lim n ++ [.text sep (.normal q)]) ∧
      Splitting.Split s (needle sep q) (cap uint n) fields ∧ result = .normal fields

variable {S : Type} {ops : Ops S} {h : Heap S}
variable {r sep lim : Value} {uint : Number → Nat} {log : Trace S}
variable {result : Completion (List Text)}

theorem output_iff (done : Executes ops h (plan r sep lim) log) :
    output uint sep log = some result ↔ CompletionOf uint ops h r sep lim log result := by
  cases log with
  | mk d w es =>
    cases d with
    | typeError | throwValue =>
      exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some (Eq.symm eq)⟩
    | normal v =>
      constructor
      · intro eq
        obtain ⟨s,t,n,u,q,recv,size,read,last,rfl⟩ := normal_iff.mp done.run
        refine ⟨s,t,n,u,q,_,recv,size,read,last,rfl,Splitting.selected ..,?_⟩
        cases n <;> exact (Option.some.inj eq).symm
      · rintro ⟨s,t,n,u,q,_,_,_,_,_,trace,cut,rfl⟩
        change es = _ at trace
        subst es
        rw [← Splitting.split_iff.mpr cut]
        cases n <;> rfl

def run (uint : Number → Nat) (ops : Ops S) (h : Heap S) (r sep lim : Value) :
    Option (Trace S × Completion (List Text)) := do
  let trace ← (plan r sep lim).run ops h
  return (trace,← output uint sep trace)

def Executed (uint : Number → Nat) (ops : Ops S) (h : Heap S) (r sep lim : Value)
    (log : Trace S) (result : Completion (List Text)) :=
  Executes ops h (plan r sep lim) log ∧ Effects ops h log.events log.result log.heap ∧
    CompletionOf uint ops h r sep lim log result

theorem execute_iff :
    run uint ops h r sep lim = some (log,result) ↔ Executed uint ops h r sep lim log result := by
  constructor
  · intro ok
    obtain ⟨trace,plan,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,rendered,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have steps := run_iff.mp plan
    exact ⟨steps,effects steps,(output_iff steps).mp rendered⟩
  · rintro ⟨steps,_,out⟩
    simp only [run,steps.run,Bind.bind,Option.bind,(output_iff steps).mpr out]
    rfl

theorem deterministic (one : Executed uint ops h r sep lim log result)
    (two : Executed uint ops h r sep lim other next) : log = other ∧ result = next :=
  Prod.mk.inj (Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two)))

end JsProof.Objects.Strings.SplitOrder
