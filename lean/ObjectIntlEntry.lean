import ObjectIntlLegacy
import ObjectIntlEndpoints

/-!
ECMA-402 (2026), method and accessor entry checks. Only the
DateTimeFormat and NumberFormat format getter and resolvedOptions
permit the optional legacy unwrap. A failed OrdinaryHasInstance check
makes the fallback symbol unobservable, even with a hostile lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Entry
inductive Step where
  | direct (service : Service)
  | optional (family : Legacy.Family)
  deriving Repr, Lean.ToExpr, DecidableEq

def Step.service : Step → Service
  | .direct s => s
  | .optional f => f.service

variable {S : Type} {A : Type}

abbrev After (S A : Type) :=
  ObjectId → List Value → Heap S → Option (Outcome S A)

def invoke (step : Step) (ops : Legacy.Ops S) (enabled : Bool) (slots : Slots)
    (self : Value) (args : List Value) (h : Heap S) (k : After S A) :=
  match step with
  | .direct s => enter slots s.name self args h k
  | .optional f => Legacy.method ops enabled f slots self args h k

def Denies (step : Step) (ops : Legacy.Ops S) (slots : Slots)
    (self : Value) (args : List Value) (h : Heap S) : Prop :=
  ∀ (enabled : Bool) (A : Type) (k : After S A),
    invoke step ops enabled slots self args h k = some (.typeError,h)

variable {slots : Slots} {step : Step} {self : Value} {args : List Value}
  {h : Heap S} {ops : Legacy.Ops S}

theorem necessary (denied : Denies step ops slots self args h) :
    initialized slots step.service.name self = false := by
  apply (rejects_iff (args:=args) (h:=h)).mp
  intro A k
  cases step <;> exact denied false A k

theorem immediate {s : Service} (blank : initialized slots s.name self = false) :
    Denies (.direct s) ops slots self args h :=
  fun _ => reject blank

theorem optional {f : Legacy.Family} (blank : initialized slots f.name self = false)
    (miss : HasInstance.ResultOf ops.ordinary h (.object ops.ctor) self (.normal false,h)) :
    Denies (.optional f) ops slots self args h := by
  intro enabled A k
  cases enabled with
  | false => exact reject blank A k
  | true =>
    cases self with
    | primitive | symbol => rfl
    | object i =>
      have eq := HasInstance.run_iff.mpr miss
      have no : slots i f.name = false := blank
      have same : Legacy.unwrap ops true f slots (.object i) h = some (.normal (.object i),h) := by
        rw [Legacy.unwrap,ite_eq_left rfl,no,eq]; rfl
      change Legacy.method ops true f slots (.object i) args h k = _
      rw [Legacy.method,same]
      exact reject blank A k

theorem no_endpoints {m : Endpoints.Method}
    (denied : Denies (.direct m.service) ops slots self args h)
    (conv : Strings.Ops S) (p : ObjectId) :
    Endpoints.run m slots conv p h self args = some (.typeError,h) :=
  Endpoints.before (necessary denied) conv p h args

end JsProof.Objects.Intl.Entry
