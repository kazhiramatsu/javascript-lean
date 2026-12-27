import ObjectStringNormalizationForm

/-! Check the receiver and optional normalization request in order.
The successful continuation is deliberately a parameter, so an early
error can be certified without approximating any Unicode algorithm. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Entrance
open Values (Text)
variable {S : Type}

def run (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value) :
    Option (Result × Heap S) :=
  if nullish v then some (.stop .typeError,h) else do
    let (completion,u) ← toText ops h v
    match completion with
    | .typeError => return (.stop .typeError,u)
    | .throwValue error => return (.stop (.thrown error),u)
    | .normal s => second ops u s arg

inductive Ran (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value) :
    Result → Heap S → Prop where
  | required : nullish v = true → Ran ops h v arg (.stop .typeError) h
  | invalid : nullish v = false → Coerced ops h v .string ops.codec.asText (.typeError,t) →
      Ran ops h v arg (.stop .typeError) t
  | thrown : nullish v = false → Coerced ops h v .string ops.codec.asText (.throwValue error,t) →
      Ran ops h v arg (.stop (.thrown error)) t
  | receiver : nullish v = false → Coerced ops h v .string ops.codec.asText (.normal s,u) →
      Second ops u s arg res t → Ran ops h v arg res t

variable {ops : Ops S} {h t : Heap S} {v : Value}

theorem run_iff : run ops h v arg = some (res,t) ↔ Ran ops h v arg res t := by
  constructor
  · intro ok
    cases bad : nullish v with
    | true => rw [run,bad] at ok; cases ok;exact .required bad
    | false =>
      rw [run,bad] at ok
      obtain ⟨⟨c,u⟩,cast,more⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | typeError => cases more;exact .invalid bad (coerce_iff.mp cast)
      | throwValue => cases more;exact .thrown bad (coerce_iff.mp cast)
      | normal => exact .receiver bad (coerce_iff.mp cast) (second_iff.mp more)
  · intro proof
    cases proof with
    | required bad => rw [run,bad];rfl
    | invalid good cast | thrown good cast => rw [run,good,toText,coerce_iff.mpr cast];rfl
    | receiver good cast more =>
      rw [run,good,toText,coerce_iff.mpr cast]
      exact second_iff.mpr more

theorem Ran.unique (one : Ran ops h v arg res t) (two : Ran ops h v arg other u) :
    res = other ∧ t = u := by
  cases Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem Ran.range (bad : Ran ops h v arg (.stop .rangeError) t) :
    ∃ s u x w, nullish v = false ∧
      Coerced ops h v .string ops.codec.asText (.normal s,u) ∧ arg = some x ∧ x ≠ .undef ∧
      Coerced ops u x .string ops.codec.asText (.normal w,t) ∧
      ∀ f : Form, w ≠ f.units := by
  cases bad with
  | receiver yes cast form =>
    obtain ⟨x,w,eq,ne,read,rejected⟩ := form.range
    exact ⟨_,_,x,w,yes,cast,eq,ne,read,rejected⟩

abbrev Answer (S A : Type) := Option (Except Failure A × Heap S)
abbrev Continue (S A : Type) := Text → Option Form → Heap S → Answer S A

def execute (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value)
    (k : Continue S A) : Option (Except Failure A × Heap S) := do
  let (res,t) ← run ops h v arg
  match res with
  | .stop error => return (.error error,t)
  | .ready s f => k s f t

def Stopped (ops : Ops S) (h : Heap S) (v : Value) (arg : Option Value)
    (error : Failure) (t : Heap S) :=
  ∀ (A : Type) (k : Continue S A), execute ops h v arg k = some (.error error,t)

theorem stopped_iff : Stopped ops h v arg error t ↔ Ran ops h v arg (.stop error) t := by
  constructor
  · intro stopped
    have hit := stopped Unit (fun _ _ _ => none)
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp hit
    cases res with
    | ready => cases done
    | stop => cases done;exact run_iff.mp start
  · intro proof A k
    rw [execute,run_iff.mpr proof]
    rfl

theorem omitted (m : Protocol.Method) (ops : Protocol.Ops S) (ed : Protocol.Edition)
    (h : Heap S) (v : Value) :
    Protocol.Executed ed ops ⟨m,v,.undef,.undef⟩ h
      ((if nullish v then .typeError else .normal none),h) := by
  apply Protocol.run_iff.mp
  cases bad : nullish v <;> cases ed <;> rw [Protocol.run] <;> dsimp only <;> rw [bad] <;> rfl

end JsProof.Objects.Strings.Entrance
