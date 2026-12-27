import ObjectArrayConcatBound

set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat

variable {S : Type}

def request (ops : Ops S) (h : Heap S) (receiver : Value) (args : List Value)
    (budget : Nat) : Option (Outcome S Value) :=
  (beginCall ops h receiver).bind fun started =>
    Outcome.bind started fun pair t => stream ops pair.2 budget t 0 (.object pair.1 :: args)

inductive Checked (ops : Ops S) (h : Heap S) (receiver : Value) (args : List Value)
    (budget : Nat) : Outcome S Value → Prop where
  | typeError : beginCall ops h receiver = some (.typeError,t) →
      Checked ops h receiver args budget (.typeError,t)
  | thrown : beginCall ops h receiver = some (.throwValue e,t) →
      Checked ops h receiver args budget (.throwValue e,t)
  | run : beginCall ops h receiver = some (.normal (i,target),t) →
      Within ops target budget t 0 (.object i :: args) out → Checked ops h receiver args budget out

variable {ops : Ops S} {h t : Heap S} {receiver v : Value} {args : List Value}
  {work budget other : Nat} {out : Outcome S Value}

theorem request_iff : request ops h receiver args budget = some out ↔
    Checked ops h receiver args budget out := by
  constructor
  · intro ok
    obtain ⟨⟨reply,next⟩,allocated,rest⟩ := Assign.bind_some_iff.mp ok
    cases reply with
    | normal pair =>
      obtain ⟨i,target⟩ := pair
      exact .run allocated (stream_iff.mp rest)
    | typeError => cases rest; exact .typeError allocated
    | throwValue => cases rest; exact .thrown allocated
  · intro checked
    cases checked with
    | typeError start | thrown start => rw [request,start]; rfl
    | run ready reads => rw [request,ready]; exact reads.complete

theorem Checked.runs (ok : Checked ops h receiver args budget out) :
    ∃ work, Executes ops h receiver args out work := by
  cases ok with
  | typeError bad => exact ⟨_,.typeError bad⟩
  | thrown bad => exact ⟨_,.thrown bad⟩
  | run start reads =>
    obtain ⟨cost,steps⟩ := reads.runs
    exact ⟨cost,.run start steps⟩

theorem Checked.success (ok : Checked ops h receiver args budget (.normal v,t)) :
    ∃ work, Executes ops h receiver args (.normal v,t) work ∧ work ≤ budget := by
  cases ok with
  | run start reads =>
    obtain ⟨cost,steps,enough⟩ := reads.normal_bound (Nat.zero_le _)
    exact ⟨cost,.run start steps,enough⟩

theorem compatible (ok : invoke ops h receiver args budget = some out) :
    request ops h receiver args budget = some out := by
  obtain ⟨cost,ran,enough⟩ := invoke_iff.mp ok
  apply request_iff.mpr
  cases ran with
  | typeError bad => exact .typeError bad
  | thrown bad => exact .thrown bad
  | run ready reads => exact .run ready (reads.within enough)

theorem normal_request_iff :
    request ops h receiver args budget = some (.normal v,t) ↔
    invoke ops h receiver args budget = some (.normal v,t) :=
  ⟨fun ok => invoke_iff.mpr (request_iff.mp ok).success,compatible⟩

theorem coherent {result : Outcome S Value}
    (first : request ops h receiver args budget = some out)
    (second : request ops h receiver args other = some result) : out = result := by
  obtain ⟨_,a⟩ := (request_iff.mp first).runs
  obtain ⟨_,b⟩ := (request_iff.mp second).runs
  exact a.deterministic b

end JsProof.Objects.ArrayConcat
