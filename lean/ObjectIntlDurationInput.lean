import ObjectIntlDurationWalk

/-!
ECMA-402 §§13.3.3–4 enter the same ToDurationRecord algorithm before any locale-sensitive partition. The edition here rejects a primitive string with RangeError. A client that also supports the Temporal string extension must independently rule out syntactically valid durations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Digits.Access (Entries literal)

inductive Input where
  | scalar (v : Value)
  | bag (entries : Entries)
  deriving Repr, Lean.ToExpr

def Input.value (h : Store) : Input → Value
  | .scalar x => x
  | .bag _ => .object h.nodes.length

def Input.after (h : Store) : Input → Store
  | .scalar _ => h
  | .bag entries => extend h entries

def analyze : Input → Option Report
  | .scalar (.object _) => none
  | .scalar (.primitive (.text _)) => some ⟨[],.error .textInput⟩
  | .scalar _ => some ⟨[],.error .wrongKind⟩
  | .bag entries => evaluate entries

inductive Analyzed (h : Store) : Input → Report → Prop where
  | scalar : (∀ i, v ≠ .object i) → (∀ s, v ≠ .primitive (.text s)) →
      Analyzed h (.scalar v) ⟨[],.error .wrongKind⟩
  | string : Analyzed h (.scalar (.primitive (.text s))) ⟨[],.error .textInput⟩
  | object : Reached h entries r → Analyzed h (.bag entries) r

theorem analyzed {h : Store} (root : h.node 0 = some {}) {x r} (ok : analyze x = some r) :
    Analyzed h x r := by
  cases x with
  | bag => exact .object (reached ok root)
  | scalar v =>
    cases v with
    | object => cases ok
    | symbol => cases ok;exact .scalar (by intro i eq;cases eq) (by intro s eq;cases eq)
    | primitive v =>
      cases v with
      | text => cases ok;exact .string
      | _ => cases ok;exact .scalar (by intro i eq;cases eq) (by intro s eq;cases eq)

/-- Project the observed failure. The formatting continuation is run only on a record. -/
def resolve (next : Record → Option Fault) (x : Input) : Option Fault := do
  let r ← analyze x
  match r.result with
  | .error e => some e.fault
  | .ok d => next d

def Fails (h : Store) (x : Input) (error : Fault) :=
  ∃ r reason, Analyzed h x r ∧ r.result = .error reason ∧ reason.fault = error ∧
    ∀ next, resolve next x = some error

def fails (x : Input) (error : Fault) : Bool := decide (resolve (fun _ => none) x = some error)

theorem fails_sound {x e} (ok : fails x e = true) {h : Store} (root : h.node 0 = some {}) :
    Fails h x e := by
  rw [fails,decide_eq_true_eq,resolve] at ok
  obtain ⟨r,hit,tail⟩ := Assign.bind_some_iff.mp ok
  cases final : r.result with
  | ok => rw [final] at tail; cases tail
  | error reason =>
    rw [final] at tail
    cases tail
    refine ⟨r,reason,analyzed root hit,final,rfl,fun next => ?_⟩
    rw [resolve,hit]
    dsimp only [Bind.bind,Option.bind]
    rw [final]

end JsProof.Objects.Intl.Duration
