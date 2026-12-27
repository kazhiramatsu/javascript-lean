import ObjectStringDispatchLaws

/-! ECMA-262 (2025) §§7.2.1, 20.2.3.3. Function.prototype.call
on a known built-in forwards the this argument unchanged. Every
method in this profile begins with RequireObjectCoercible. The rest
of that method is an arbitrary continuation with arbitrary effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Require
variable {S A : Type} {h : Heap S}

def receiver : List Value → Value
  | [] => .undef
  | v :: _ => v

def supplied : List Value → List Value
  | [] => []
  | _ :: rest => rest

def require (v : Value) : Completion Value :=
  if nullish v then .typeError else .normal v

theorem rejected : require v = .typeError ↔ v = .undef ∨ v = .primitive .null := by
  cases v with
  | primitive d =>
    cases d with
    | undef => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    | null => exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
    | _ => exact ⟨fun eq => (by cases eq),fun eq => by rcases eq with a|b <;> cases ‹_ = _›⟩
  | _ => exact ⟨fun eq => (by cases eq),fun eq => by rcases eq with a|b <;> cases ‹_ = _›⟩

abbrev Continue (S A : Type) := Heap S → Value → List Value → Option (Outcome S A)

def call (k : Continue S A) (h : Heap S) (args : List Value) :=
  Outcome.bind (require (receiver args),h) (fun v t => k t v (supplied args))

theorem resume (valid : nullish (receiver args) = false) (k : Continue S A) (h : Heap S) :
    call k h args = k h (receiver args) (supplied args) := by
  rw [call,require,valid]
  rfl

theorem stop (bad : nullish (receiver args) = true) (k : Continue S A) (h : Heap S) :
    call k h args = some (.typeError,h) := by
  rw [call,require,bad]
  rfl

def Immediate (h : Heap S) (args : List Value) :=
  ∀ (A : Type) (k : Continue S A), call k h args = some (.typeError,h)

theorem immediate_iff : Immediate h args ↔ nullish (receiver args) = true := by
  constructor
  · intro ok
    cases eq : nullish (receiver args) with
    | true => rfl
    | false =>
      have impossible := ok Unit (fun _ _ _ => none)
      rw [resume eq] at impossible
      cases impossible
  · exact fun bad _ k => stop bad k h

theorem protocol (bad : Immediate h args) (ops : Protocol.Ops S)
    (edition : Protocol.Edition) (m : Protocol.Method) (pattern extra : Value) :
    Protocol.Executed edition ops ⟨m,receiver args,pattern,extra⟩ h (.typeError,h) :=
  Protocol.run_iff.mp (Protocol.rejects (immediate_iff.mp bad) _ _ _)

end JsProof.Objects.Strings.Require
