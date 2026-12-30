import ObjectRegExpLegacyAccess
import ObjectRegExpRecompileOrder

/-! The proposal checks the receiver's realm and legacy capability
after RequireInternalSlot and before inspecting either argument.
When metadata for a branded object is unavailable the executor has no
answer. An enabled local receiver uses the existing Annex B algorithm. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyAccess
open Values (Text)
open RegExpRecompile (Runtime Memory Reply require Compiled compiled_iff)

structure Brand where
  realm : Nat
  enabled : Bool
  deriving DecidableEq, Lean.ToExpr, Repr

def allocate (realm : Nat) (owner newTarget : ObjectId) : Brand :=
  ⟨realm,decide (newTarget = owner)⟩

theorem intrinsic (realm owner : Nat) :
    allocate realm owner owner = ⟨realm,true⟩ := by
  rw [allocate,decide_eq_true rfl]

theorem subclass (realm : Nat) (other : newTarget ≠ owner) :
    allocate realm owner newTarget = ⟨realm,false⟩ := by
  rw [allocate,decide_eq_false other]

abbrev Brands := ObjectId → Option Brand

variable {α S : Type} {r : Runtime α S} {m : Memory α S}
  {realm : Nat} {brands : Brands} {x p f : Value}

def compile (r : Runtime α S) (realm : Nat) (brands : Brands)
    (m : Memory α S) (x p f : Value) : Option (Reply α S) :=
  match require m x with
  | none => some (.typeError,m)
  | some i =>
    match brands i with
    | none => none
    | some b =>
      if b.realm = realm ∧ b.enabled = true then RegExpRecompile.compile r m x p f
      else some (.typeError,m)

inductive LegacyCompiled (r : Runtime α S) (realm : Nat) (brands : Brands)
    (m : Memory α S) (x p f : Value) : Reply α S → Prop where
  | unbranded : require m x = none → LegacyCompiled r realm brands m x p f (.typeError,m)
  | otherRealm : require m x = some i → brands i = some b → b.realm ≠ realm →
      LegacyCompiled r realm brands m x p f (.typeError,m)
  | disabled : require m x = some i → brands i = some ⟨realm,false⟩ →
      LegacyCompiled r realm brands m x p f (.typeError,m)
  | localReceiver {out : Reply α S} : require m x = some i → brands i = some ⟨realm,true⟩ →
      Compiled r m x p f out → LegacyCompiled r realm brands m x p f out

theorem compile_iff {out : Reply α S} : compile r realm brands m x p f = some out ↔
    LegacyCompiled r realm brands m x p f out := by
  constructor
  · unfold compile
    cases hit : require m x with
    | none => intro eq;cases eq;exact .unbranded hit
    | some i =>
      dsimp only
      cases known : brands i with
      | none => intro eq;cases eq
      | some b =>
        obtain ⟨origin,enabled⟩ := b
        if same : origin = realm then
          subst origin
          cases enabled with
          | false =>
            dsimp only
            rw [ite_eq_right (fun bad => Bool.noConfusion bad.2)]
            intro eq;cases eq;exact .disabled hit known
          | true =>
            dsimp only
            rw [ite_eq_left (And.intro rfl rfl)]
            exact fun ok => .localReceiver hit known (compiled_iff.mp ok)
        else
          dsimp only
          rw [ite_eq_right (fun bad => same bad.1)]
          intro eq;cases eq;exact .otherRealm hit known same
  · intro ok
    unfold compile
    cases ok with
    | unbranded missing => rw [missing]
    | otherRealm hit brand ne =>
      rw [hit];dsimp only;rw [brand];dsimp only;rw [ite_eq_right (fun bad => ne bad.1)]
    | disabled hit brand =>
      rw [hit];dsimp only;rw [brand];dsimp only;rw [ite_eq_right (fun bad => Bool.noConfusion bad.2)]
    | localReceiver hit brand done =>
      rw [hit];dsimp only;rw [brand];dsimp only;rw [ite_eq_left (And.intro rfl rfl)]
      exact compiled_iff.mpr done

theorem unchanged (hit : require m x = some i) (brand : brands i = some ⟨realm,true⟩) :
    compile r realm brands m x p f = RegExpRecompile.compile r m x p f := by
  rw [compile,hit];dsimp only;rw [brand];dsimp only;rw [ite_eq_left (And.intro rfl rfl)]

theorem deterministic (a : LegacyCompiled r realm brands m x p f u)
    (b : LegacyCompiled r realm brands m x p f v) : u = v :=
  Option.some.inj ((compile_iff.mpr a).symm.trans (compile_iff.mpr b))

end JsProof.Objects.RegExpLegacyAccess
