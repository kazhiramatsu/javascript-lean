import Test262Uint8GuardEffects

/-!
All admitted Script forms. Non-string rejection quantifies over every receiver, including unbound calls. Constructor checks retain argument evaluation. Detached getters have distinct temporal order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

open JsProof.Test262.Uint8Store (Target ready Ready.viewed Viewed)

inductive Profile where
  | constructor | string | detach
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | construct (m : Method) (count : Nat)
  | rejectString (m : Method) (count : Nat)
  | detached (m : Method) (seed : List Nat) (input : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.profile : Program → Profile
  | .construct .. => .constructor
  | .rejectString .. => .string
  | .detached .. => .detach

def Program.method : Program → Method
  | .construct m _ | .rejectString m _ | .detached m .. => m

def Program.seed : Program → List Nat
  | .construct _ n | .rejectString _ n => List.replicate n 0
  | .detached _ data _ => data

def Program.legal : Program → Bool
  | .construct m n => if m.factory then n == 0 else decide (n ≤ 4096)
  | .rejectString m n =>
    m.decoding && (if m.factory then n == 0 else decide (n ≤ 4096))
  | .detached m data arg =>
    !m.factory && (m.decoding || (data.all (· == 0) && arg.isEmpty))

def Program.valid (p : Program) :=
  p.legal && ready (.full p.seed)

def Program.detachCount : Program → Nat
  | .detached m .. => if m.base64 then 2 else 1
  | _ => 0

def Program.nChecks : Program → Nat
  | .construct .. => 2
  | .rejectString m _ => if m.base64 then 5 else 2
  | .detached .toBase64 .. => 4
  | .detached .setFromBase64 .. => 3
  | .detached .. => 1

/-- Resolve the unmodified property on the constructor or on the
prototype of a fresh view. The relevant projection omits unrelated
properties. Identities here only name these method-dispatch objects. -/
def intrinsic (m : Method) : Heap Unit :=
  let holder : Object := {properties := [(key m.key,.data (.object 2) true false true)]}
  ⟨[holder,{prototype := some 0},{}],()⟩

def reference (m : Method) : Nat := if m.factory then 0 else 1

theorem method_read (m : Method) (call : Calls Unit) :
    Get call (intrinsic m) (reference m) (key m.key) (.object (reference m)) 2
      (.normal (.object 2),intrinsic m) := by
  apply get_iff.mpr
  cases m <;> rfl

structure Attempted (m : Method) : Prop where
  probe : Constructors.HelperReturns (.method m.entry) false
  missing : ¬ Constructors.Constructible (.method m.entry)
  effect : ∀ now start,
    Constructors.EvaluateNew MethodExtensions.edition26 now m.attempt start .typeError start

def untouched (m : Method) (n : Nat) (hook : Hook) :=
  ∀ receiver, prepare (realm n hook) m receiver badString (optionArg hook) (fresh n hook) =
    some (.typeError,fresh n hook)

def direct (m : Method) (n : Nat) (s : Text) :=
  prepare (realm n .absent) m target (m.argument s) .undef (closed n .absent [.detached]) =
    some (.typeError,closed n .absent [.detached])

def during (m : Method) (n : Nat) (s : Text) :=
  prepare (realm n .detach) m target (m.argument s) (.object 0) (fresh n .detach) =
    some (.typeError,closed n .detach [access,.detached])

def following (m : Method) (n : Nat) (s : Text) :=
  prepare (realm n .observe) m target (m.argument s) (.object 0) (closed n .observe [.detached]) =
    some (.typeError,closed n .observe [.detached,access])

def Effects : Program → Prop
  | .construct m _ => Attempted m
  | .rejectString m n => untouched m n .absent ∧ (m.base64 = true → untouched m n .poison)
  | .detached m xs s =>
    let n := xs.length
    (∀ hook, (fresh n hook).extra.detach = some (closed n hook [.detached]).extra) ∧
    match m with
    | .toBase64 => during m n s ∧ following m n s
    | .setFromBase64 => direct m n s ∧ during m n s
    | _ => direct m n s

structure Runs (p : Program) : Prop where
  legal : p.legal = true
  safe : Uint8Store.Ready (.full p.seed)
  allocated : p.method.factory = false → Viewed (.full p.seed)
  table : Constructors.Binds MethodExtensions.edition26 p.method.path.names p.method.entry
  methodRead : ∀ call, Get call (intrinsic p.method) (reference p.method) (key p.method.key)
    (.object (reference p.method)) 2 (.normal (.object 2),intrinsic p.method)
  effect : Effects p

theorem effects (ok : p.legal = true) : Effects p := by
  cases p with
  | construct m n => exact ⟨(nonconstructor m).1,(nonconstructor m).2,new_rejected m⟩
  | rejectString m n =>
    have decode := ((Bool.and_eq_true _ _).mp ok).1
    exact ⟨no_string_or_options m decode n .absent,
      fun _ => no_string_or_options m decode n .poison⟩
  | detached m xs s =>
    have member : m.factory = false := by
      have gate : (!m.factory) = true := ((Bool.and_eq_true _ _).mp ok).1
      rwa [Bool.not_eq_true'] at gate
    refine ⟨detach_now _,?_⟩
    cases m with
    | toBase64 => exact ⟨detaching_getter _ rfl rfl _ _,observes_detached _ rfl rfl _ _⟩
    | setFromBase64 => exact ⟨already_detached _ rfl _ _,detaching_getter _ rfl rfl _ _⟩
    | _ => exact already_detached _ member _ _

theorem valid_iff : p.valid = true ↔ Runs p := by
  rw [Program.valid,Bool.and_eq_true,Uint8Store.ready_iff]
  constructor
  · rintro ⟨ok,safe⟩
    exact ⟨ok,safe,fun _ => safe.viewed,bound _,method_read _,effects ok⟩
  · intro done
    exact ⟨done.legal,done.safe⟩

def approved (profile : Profile) (p : Program) :=
  decide (p.profile = profile) && p.valid

theorem approved_iff : approved profile p = true ↔ p.profile = profile ∧ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,valid_iff]

end JsProof.Test262.Uint8Guard
