import JModelArraySetterInstall

/-! Test the delivered value or exception in the heap returned by the
method. Only the bind form can further change the environment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

def compare (x : V) (neg : Bool) (expected : SetterScripts.Scalar) : Code Unit :=
  fetch expected.eval fun d => insist (ArrayScripts.same neg x (.primitive d)) (.done ())

theorem compare_effect (x neg expected h) :
    effect (compare x neg expected) h = (SetterScripts.compare x h neg expected).map receipt := by
  rw [compare,SetterScripts.compare]
  apply found
  intro d
  apply allow
  intro _
  rfl

def observe (out : Objects.Completion V) : Expect → Code Unit
  | .throws reason => .read fun t => insist (SearchEffects.matchesError t reason out) (.done ())
  | .bind fresh name =>
    match out with
    | .normal x => .read fun t => insist (fresh || (SearchEffects.lookup t name).isSome)
        (.write (SearchEffects.bindName t name x) (.done ()))
    | _ => .blocked "abrupt binding"
  | .discard =>
    match out with
    | .normal _ => .done ()
    | _ => .blocked "abrupt statement"
  | .check =>
    match out with
    | .normal (.primitive (.flag true)) => .done ()
    | _ => .blocked "expected true"
  | .same neg d =>
    match out with
    | .normal x => compare x neg d
    | _ => .blocked "expected normal result"

theorem observe_effect (out want h) :
    effect (observe out want) h = (Expect.finish h out want).map receipt := by
  cases want with
  | throws reason =>
    rw [observe,effect,Expect.finish]
    cases SearchEffects.matchesError h reason out <;> rfl
  | bind fresh name =>
    cases out with
    | normal x =>
      change effect (insist (fresh || (SearchEffects.lookup h name).isSome)
        (.write (SearchEffects.bindName h name x) (.done ()))) h =
        ((do guard (fresh || (SearchEffects.lookup h name).isSome)
             return SearchEffects.bindName h name x) : Option Realm).map receipt
      apply allow
      intro _
      rfl
    | _ => rfl
  | discard => cases out <;> rfl
  | check =>
    rcases out with ⟨⟨_|_|(_|_)|_|_|_⟩|_|_⟩|_|_ <;> rfl
  | same neg d =>
    cases out with
    | normal x => exact compare_effect x neg d h
    | _ => rfl

def matchNormal (read : ResultCode V) (neg : Bool) (expected : SetterScripts.Scalar) : Code Unit :=
  read.bind fun
  | .normal x => compare x neg expected
  | _ => .blocked "abrupt access"

theorem match_effect {read : ResultCode V} {ref : Option (Outcome SetterScripts.State V)}
    (read_ok : effect read h = ref) (neg expected) :
    effect (matchNormal read neg expected) h =
      (do let (.normal x,t) ← ref | none
          SetterScripts.compare x t neg expected).map receipt := by
  rw [matchNormal]
  apply Flow.Linear.Gate.value read_ok
  intro out t
  cases out with
  | normal x => exact compare_effect x neg expected t
  | _ => rfl

end JsProof.JSCert.Registered.ArraySetterVM
