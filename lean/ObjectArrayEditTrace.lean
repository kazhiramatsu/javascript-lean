import ObjectArrayEditAction

/-! An edit trace records every attempted operation, including a failing
one. The committed prefix theorem isolates all completed actions and the
exact heap handed to the failing action. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEdit

structure Trace (S : Type) where
  result : Completion Unit
  heap : Heap S
  actions : List Action
  deriving Repr, DecidableEq

variable {S : Type}

def Trace.prepend (a : Action) (tr : Trace S) : Trace S :=
  {tr with actions := a :: tr.actions}

def perform (ops : Ops S) (h : Heap S) : List Action → Option (Trace S)
  | [] => some ⟨.normal (),h,[]⟩
  | a :: rest => do
    let (result,t) ← a.perform ops h
    match result with
    | .normal () => (perform ops t rest).map (Trace.prepend a)
    | .throwValue e => some ⟨.throwValue e,t,[a]⟩
    | .typeError => some ⟨.typeError,t,[a]⟩

inductive Steps (ops : Ops S) : Heap S → List Action → Trace S → Prop where
  | done : Steps ops h [] ⟨.normal (),h,[]⟩
  | more : Action.perform ops h a = some (.normal (),t) → Steps ops t rest tr →
      Steps ops h (a :: rest) (tr.prepend a)
  | thrown : Action.perform ops h a = some (.throwValue e,t) →
      Steps ops h (a :: rest) ⟨.throwValue e,t,[a]⟩
  | typeError : Action.perform ops h a = some (.typeError,t) →
      Steps ops h (a :: rest) ⟨.typeError,t,[a]⟩

variable {ops : Ops S} {h t : Heap S} {jobs : List Action} {tr other : Trace S}

theorem Steps.result (ok : Steps ops h jobs tr) : perform ops h jobs = some tr := by
  induction ok with
  | done => rfl
  | typeError failed | thrown failed => rw [perform,failed]; rfl
  | more success _ ih =>
    rw [perform,success]
    exact congrArg (Option.map _) ih

theorem perform_iff : perform ops h jobs = some tr ↔ Steps ops h jobs tr := by
  refine ⟨?_,Steps.result⟩
  intro ok
  induction jobs generalizing h tr with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [perform] at ok
    obtain ⟨⟨answer,t⟩,ran,tail⟩ := Assign.bind_some_iff.mp ok
    cases answer with
    | normal token =>
      cases token
      obtain ⟨_,more,rfl⟩ := Assign.map_some tail
      exact .more ran (ih more)
    | typeError => cases tail; exact .typeError ran
    | throwValue => cases tail; exact .thrown ran

theorem Steps.deterministic (a : Steps ops h jobs tr) (b : Steps ops h jobs other) :
    tr = other := Option.some.inj (a.result.symm.trans b.result)

theorem Steps.complete (ok : Steps ops h jobs tr) (normal : tr.result = .normal ()) :
    tr.actions = jobs := by
  induction ok with
  | done => rfl
  | more _ _ ih => exact congrArg (List.cons _) (ih normal)
  | typeError | thrown => cases normal

theorem Steps.committed (ok : Steps ops h jobs tr) (failed : tr.result ≠ .normal ()) :
    ∃ before a after prior,
      jobs = before ++ a :: after ∧ tr.actions = before ++ [a] ∧
      Steps ops h before ⟨.normal (),prior,before⟩ ∧
      Action.perform ops prior a = some (tr.result,tr.heap) := by
  induction ok with
  | done => exact False.elim (failed rfl)
  | thrown stopped | typeError stopped => exact ⟨[],_,_,_,rfl,rfl,.done,stopped⟩
  | more first _ ih =>
    obtain ⟨before,a,after,prior,rfl,actions,completed,stop⟩ := ih failed
    exact ⟨_ :: before,a,after,prior,rfl,congrArg (List.cons _) actions,.more first completed,stop⟩

theorem Steps.append {earlier suffix : List Action}
    (before : Steps ops h earlier ⟨.normal (),t,earlier⟩)
    (after : Steps ops t suffix tr) :
    Steps ops h (earlier ++ suffix) {tr with actions := earlier ++ tr.actions} := by
  induction earlier generalizing h with
  | nil => cases before; exact after
  | cons a rest ih =>
    have done := perform_iff.mpr before
    rw [perform] at done
    obtain ⟨⟨out,next⟩,first,tail⟩ := Assign.bind_some_iff.mp done
    cases out with
    | normal token =>
      cases token
      obtain ⟨⟨result,final,seen⟩,ran,eq⟩ := Assign.map_some tail
      cases eq
      exact .more first (ih (perform_iff.mp ran))
    | _ => cases tail

end JsProof.Objects.ArrayEdit
