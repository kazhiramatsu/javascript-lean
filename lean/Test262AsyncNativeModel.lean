import Test262AsyncFromSyncSyntax

/-!
ECMA-262 (2025) §§7.1.1.1, 10.5.15, 20.2.3.3 and 20.2.3.5. The TypeError path is fixed by non-callability. A proxy preserves callability but does not inherit the target's available source text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNative
open Values (Text)

/-- The receiver is distinct from the (always callable) intrinsic.
The available-source branch assumes the default host policy. -/
inductive Obj where
  | ordinary
  | captured (source : Text)
  | builtin (initialName : Option Text)
  | bound
  | proxy (target : Obj)
  deriving Lean.ToExpr

def Obj.callable : Obj → Bool
  | .ordinary => false
  | .proxy target => target.callable
  | _ => true

inductive Receiver where
  | undef | null | obj (object : Obj)
  deriving Lean.ToExpr

def Receiver.callable : Receiver → Bool
  | .obj object => object.callable
  | _ => false

/-- The NativeFunction case requires a grammar-conforming rendering.
An initial name, if present, adds a constraint for a built-in. This
part of the outcome is deliberately abstract, with no chosen string. -/
inductive Result where
  | exact (s : Text)
  | native (initialName : Option Text)
  | typeError
  deriving DecidableEq, Lean.ToExpr

def stringify : Receiver → Result
  | .obj (.captured s) => .exact s
  | .obj (.builtin name) => .native name
  | .obj .bound => .native none
  | .obj (.proxy o) => if o.callable then .native none else .typeError
  | _ => .typeError

theorem error_iff {x : Receiver} : stringify x = .typeError ↔ x.callable = false := by
  cases x with
  | undef | null => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | obj o =>
    cases o with
    | ordinary => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | proxy t =>
      change (if t.callable then Result.native none else .typeError) = .typeError ↔
        t.callable = false
      cases t.callable <;> simp
    | _ => constructor <;> intro h <;> cases h

theorem proxy_iff (target : Obj) :
    stringify (.obj (.proxy target)) = .native none ↔ target.callable = true := by
  rw [stringify]
  cases target.callable <;> simp

theorem proxy_no_source (target : Obj) (s : Text) :
    stringify (.obj (.proxy target)) ≠ .exact s := by
  rw [stringify]
  cases target.callable <;> intro h <;> cases h

/-- The only admitted conversion is String(obj) for an ordinary object
whose own toString is the pristine Function.prototype.toString. The
string hint attempts this method first. An exception precludes valueOf. -/
inductive Path where
  | direct (arg : Receiver)
  | stringHint
  deriving Lean.ToExpr

inductive Event where
  | call | string | readToString | builtin | caught
  deriving DecidableEq, Lean.ToExpr

def Path.receiver : Path → Receiver
  | .direct x => x
  | .stringHint => .obj .ordinary

def Path.enter : Path → List Event
  | .direct _ => [.call,.builtin]
  | .stringHint => [.string,.readToString,.builtin]

def run (p : Path) : Result × List Event :=
  (stringify p.receiver,p.enter)

def observe (p : Path) : Option (List Event) :=
  match run p with
  | (.typeError,events) => some (events ++ [.caught])
  | _ => none

theorem observed_iff {p : Path} {events : List Event} :
    observe p = some events ↔
      p.receiver.callable = false ∧ events = p.enter ++ [.caught] := by
  rw [← error_iff]
  unfold observe run
  cases stringify p.receiver <;> simp [eq_comm]

theorem no_fallback :
    run .stringHint = (.typeError,[.string,.readToString,.builtin]) ∧
    observe .stringHint = some [.string,.readToString,.builtin,.caught] :=
  ⟨rfl,rfl⟩

end JsProof.Test262.AsyncNative
