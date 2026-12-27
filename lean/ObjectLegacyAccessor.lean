import ObjectLegacyAccessorLookup

/-!
Each declared operation has a fixed order of effects. ToObject is first.
Definitions reject a non-callable accessor before key conversion, then
supply a partial descriptor to DefinePropertyOrThrow. Matching an abrupt
completion never turns an unsupported operation into a JavaScript error.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Legacy
open Properties

inductive Action where
  | define (side : Side) (method : ObjectId)
  | lookup (side : Side)
  deriving Repr, DecidableEq

variable {S : Type}

def authorize (ops : Operations S) (h : Heap S) (arg : Value) : Method → Option Action
  | .lookup side => some (.lookup side)
  | .define side =>
    match arg with
    | .object id => if ops.callable h id then some (.define side id) else none
    | _ => none

def apply (ops : Operations S) (h : Heap S) (i : ObjectId) (k : Key) :
    Action → Option (Outcome S Value)
  | .lookup side => lookup ops side k h i h.nodes.length
  | .define side fn => (ops.define h i k (side.fields fn)).map (Outcome.map fun _ => .undef)

def run (ops : Operations S) (h : Heap S) (method : Method) (receiver property arg : Value) :
    Option (Outcome S Value) := do
  let obj ← Lineage.coerce ops.realm h receiver
  obj.bind fun i t => do
    let some action := authorize ops t arg method | return (.typeError,t)
    let key ← ops.propertyKey t property
    key.bind fun k u => apply ops u i k action

def Performs (ops : Operations S) (h : Heap S) (i : ObjectId) (k : Key) (action : Action)
    (out : Outcome S Value) : Prop :=
  match action with
  | .lookup side => Lookup ops side k h i h.nodes.length out
  | .define side fn => ∃ r, ops.define h i k (side.fields fn) = some r ∧
      out = r.map (fun _ => .undef)

inductive Executes (ops : Operations S) (h : Heap S) (m : Method)
    (receiver property arg : Value) : Outcome S Value → Prop where
  | badReceiver : Lineage.coerce ops.realm h receiver = some (.typeError,t) →
      Executes ops h m receiver property arg (.typeError,t)
  | abruptReceiver : Lineage.coerce ops.realm h receiver = some (.throwValue e,t) →
      Executes ops h m receiver property arg (.throwValue e,t)
  | badFunction : Lineage.coerce ops.realm h receiver = some (.normal i,t) →
      authorize ops t arg m = none → Executes ops h m receiver property arg (.typeError,t)
  | badKey : Lineage.coerce ops.realm h receiver = some (.normal i,t) →
      authorize ops t arg m = some action → ops.propertyKey t property = some (.typeError,u) →
      Executes ops h m receiver property arg (.typeError,u)
  | abruptKey : Lineage.coerce ops.realm h receiver = some (.normal i,t) →
      authorize ops t arg m = some action → ops.propertyKey t property = some (.throwValue e,u) →
      Executes ops h m receiver property arg (.throwValue e,u)
  | operation : Lineage.coerce ops.realm h receiver = some (.normal i,t) →
      authorize ops t arg m = some action → ops.propertyKey t property = some (.normal k,u) →
      Performs ops u i k action out → Executes ops h m receiver property arg out

variable {ops : Operations S} {m : Method} {h t : Heap S} {receiver property arg : Value}
  {side : Side} {action : Action} {i fn : ObjectId} {k : Key} {out : Outcome S Value}

theorem apply_iff : apply ops h i k action = some out ↔ Performs ops h i k action out := by
  cases action with
  | lookup => exact lookup_iff
  | define side fn =>
    rw [apply,Performs]
    constructor
    · cases result : ops.define h i k (side.fields fn) with
      | none => intro bad; cases bad
      | some r => intro ok; cases ok; exact ⟨r,rfl,rfl⟩
    · rintro ⟨r,performed,rfl⟩
      rw [performed]; rfl

theorem Executes.run (steps : Executes ops h m receiver property arg out) :
    Legacy.run ops h m receiver property arg = some out := by
  cases steps with
  | badReceiver bad | abruptReceiver bad => rw [Legacy.run,bad]; rfl
  | badFunction first missing =>
    rw [Legacy.run,first]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [missing]; rfl
  | badKey first allowed bad | abruptKey first allowed bad =>
    rw [Legacy.run,first]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [allowed]
    dsimp only
    rw [bad] <;> rfl
  | operation first allowed key performed =>
    rw [Legacy.run,first]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [allowed]
    dsimp only
    rw [key]
    exact apply_iff.mpr performed

theorem run_iff : run ops h m receiver property arg = some out ↔
    Executes ops h m receiver property arg out := by
  refine ⟨?_,Executes.run⟩
  rw [run]
  cases first : Lineage.coerce ops.realm h receiver with
  | none => intro bad; cases bad
  | some r =>
    obtain ⟨completion,t⟩ := r
    cases completion with
    | typeError => intro ok; cases ok; exact .badReceiver first
    | throwValue => intro ok; cases ok; exact .abruptReceiver first
    | normal i =>
      dsimp only [Bind.bind,Option.bind,Outcome.bind]
      cases chosen : authorize ops t arg m with
      | none => intro ok; cases ok; exact .badFunction first chosen
      | some action =>
        dsimp only
        cases key : ops.propertyKey t property with
        | none => intro bad; cases bad
        | some result =>
          obtain ⟨completed,u⟩ := result
          cases completed with
          | typeError => intro ok; cases ok; exact .badKey first chosen key
          | throwValue => intro ok; cases ok; exact .abruptKey first chosen key
          | normal k => intro ok; exact .operation first chosen key (apply_iff.mp ok)

theorem determinism {other} (a : Executes ops h m receiver property arg out)
    (b : Executes ops h m receiver property arg other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

theorem nullish (bad : Lineage.Nullish receiver) :
    run ops h m receiver property arg = some (.typeError,h) := by
  rcases bad with rfl | rfl <;> rfl

theorem not_callable (first : Lineage.coerce ops.realm h receiver = some (.normal i,t))
    (invalid : ∀ id, arg = .object id → ops.callable t id = false) :
    run ops h (.define side) receiver property arg = some (.typeError,t) := by
  refine (Executes.badFunction first ?_).run
  cases arg with
  | object id => rw [authorize,invalid id rfl]; rfl
  | _ => rfl

theorem key_before_lookup {v : Value} (first :
    Lineage.coerce ops.realm h receiver = some (.normal i,t))
    (bad : ops.propertyKey t property = some (.throwValue v,h')) :
    run ops h (.lookup side) receiver property arg = some (.throwValue v,h') :=
  (Executes.abruptKey first (action := .lookup side) rfl bad).run

end JsProof.Objects.Legacy
