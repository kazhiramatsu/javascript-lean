import JModelArrayJoinRoute

/-! Descend only when the value being converted is an array. Exhaustion
on an array is blocked. A nonprimitive result returned by its stringifier
is a different outcome and raises a TypeError. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (dispatch render)

def finalText (print : Printer) : V → ResultCode Text
  | .object _ => .done .typeError
  | v => primitive print v

def recurse (print : Printer) : Nat → Convert
  | 0, .object i => .read fun h =>
    if ArrayScripts.isArray (SearchEffects.project h) i then .blocked "render depth"
    else nonArray print i
  | depth+1, .object i => .read fun h =>
    if ArrayScripts.isArray (SearchEffects.project h) i then
      next (Flow.JoinDispatch.stringify (dispatcher (recurse print depth))
        (dispatch (render print depth)) (.object i)) (finalText print)
    else nonArray print i
  | _, v => primitive print v

theorem recurses (print depth) : Models (recurse print depth) (render print depth) := by
  induction depth with
  | zero =>
    intro v h
    cases v with
    | object i =>
      rw [recurse,effect,render]
      cases ArrayScripts.isArray (SearchEffects.project h) i with
      | false => exact object_effect print i h
      | true => rfl
    | primitive d => exact primitive_effect print (.primitive d) h
    | symbol s => exact primitive_effect print (.symbol s) h
  | succ depth ih =>
    intro v h
    cases v with
    | object i =>
      rw [recurse,effect,render]
      cases ArrayScripts.isArray (SearchEffects.project h) i with
      | false => exact object_effect print i h
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,Flow.ObjectEffect.next]
        apply receiving (effect_of_implements
          (Flow.JoinDispatch.stringify_iff (routes ih) (.object i)) h)
        intro out t
        cases out with
        | normal x =>
          cases x with
          | object => rfl
          | primitive d => exact primitive_effect print (.primitive d) t
          | symbol s => exact primitive_effect print (.symbol s) t
        | _ => rfl
    | primitive d => exact primitive_effect print (.primitive d) h
    | symbol s => exact primitive_effect print (.symbol s) h

theorem exhausted {print : Printer} (array : ArrayScripts.isArray (SearchEffects.project h) i = true)
    (out : Objects.Completion Text) :
    ¬ Runs machine (recurse print 0 (.object i)) h out t := by
  rw [recurse,Runs.read_iff,ite_eq_left array]
  intro bad
  cases bad

theorem nested_object {print : Printer} {depth j : Nat}
    (array : ArrayScripts.isArray (SearchEffects.project h) i = true)
    (obj : Runs machine (Flow.JoinDispatch.stringify (dispatcher (recurse print depth))
      (dispatch (render print depth)) (.object i)) h (.normal (.object j)) t) :
    Runs machine (recurse print (depth+1) (.object i)) h .typeError t := by
  rw [recurse,Runs.read_iff,ite_eq_left array,Flow.ObjectEffect.next,Runs.bind_iff]
  exact ⟨_,_,obj,.done⟩

end JsProof.JSCert.Registered.ArrayJoinVM
