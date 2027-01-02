import JModelAsyncForeign
import Test262AsyncConstructRealmScript

/-!
Observe the creator's heap before next. The suspended body is still
inert when the function and generator prototype chains are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncCounter
open AsyncMachine Flow.Linear Test262
open GeneratorMeta (World key generatorProto)
open AsyncConstruct.Foreign (Ready Activation Created put globalA target bCtor fresh
  reflect call aObjectCtor prepare counter)

def activate (fn : Created) : Code World Activation :=
  .read fun t =>
  fetch (t.data bCtor (key "prototype")) fun expected =>
  fetch (t.parent fn.id) fun actual =>
  insist (decide (actual = expected)) <|
  fetch (t.data fn.id (key "prototype")) fun proto =>
  match proto with
  | .object p =>
    fetch (t.parent p) fun base =>
    insist (decide (base = .object generatorProto)) <|
    (Flow.Plan.action (fun h => call h fn) "generator activation failed").bind fun a =>
    .read fun u =>
    fetch (u.instanceTest (.object a.generator) aObjectCtor) fun hit =>
    insist hit (.done a)
  | _ => .blocked "generator prototype is not an object"

def instantiate (source : Values.Text) : Code World Activation :=
  (AsyncMachine.modify fun h => put h globalA "calls" (counter 0)).bind fun _ =>
  (AsyncMachine.modify fun h => put h target "prototype" (.primitive .null)).bind fun _ =>
  (Flow.Plan.action (fun h => reflect h [source]) "construction failed").bind activate

theorem pick {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl

theorem stop {A B : Type} (k : A → Option B) : (none >>= k) = none := rfl

theorem snapshot (source : Values.Text) :
    (effect (instantiate source) fresh >>= fun r => some (Ready.mk r.1 r.2)) =
      prepare source := by
  have assoc {A B C : Type} (v : Option A) (f : A → Option B) (g : B → Option C) :
      ((v >>= f) >>= g) = (v >>= fun x => f x >>= g) := by cases v <;> rfl
  have tested (p : Prop) [Decidable p] : (guard (decide p) : Option Unit) = guard p := by
    by_cases hp : p <;> simp [guard,hp]
  rw [prepare,instantiate]
  rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup,assoc,assoc]
  apply AsyncRealm.Star.branch
  intro t
  rw [effect,effect,pick,sequence,AsyncMachine.modify,effect,Flow.Linear.lookup,assoc,assoc]
  apply AsyncRealm.Star.branch
  intro u
  rw [effect,effect,pick,sequence,Flow.Linear.action,assoc]
  apply AsyncRealm.Star.branch
  rintro ⟨fn,h⟩
  dsimp only
  rw [activate,effect,Flow.Linear.lookup,assoc]
  apply AsyncRealm.Star.branch
  intro expected
  rw [Flow.Linear.lookup,assoc]
  apply AsyncRealm.Star.branch
  intro actual
  rw [Flow.Linear.test,tested,assoc]
  apply AsyncRealm.Star.branch
  intro
  rw [Flow.Linear.lookup,assoc]
  apply AsyncRealm.Star.branch
  intro proto
  cases proto with
  | object i =>
    rw [Flow.Linear.lookup,assoc]
    apply AsyncRealm.Star.branch
    intro base
    rw [Flow.Linear.test,tested,assoc]
    apply AsyncRealm.Star.branch
    intro
    rw [sequence,Flow.Linear.action,assoc]
    apply AsyncRealm.Star.branch
    rintro ⟨a,z⟩
    rw [effect,Flow.Linear.lookup,assoc]
    apply AsyncRealm.Star.branch
    intro hit
    rw [Flow.Linear.test,assoc]
    apply AsyncRealm.Star.branch
    intro
    rfl
  | _ => rfl

theorem paused {source : Values.Text} {a : Activation} {t : World} :
    Ends (instantiate source) fresh a t ↔ prepare source = some ⟨a,t⟩ := by
  rw [relation,runs_iff,← snapshot]
  cases effect (instantiate source) fresh with
  | none => constructor <;> intro h <;> cases h
  | some pair =>
    obtain ⟨_,_⟩ := pair
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.JSCert.Registered.AsyncCounter
