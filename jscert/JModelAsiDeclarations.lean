import JModelAsiDepth

/-!
Assignments check the binding before evaluating the right side.
An initializer that calls a closure continues in its resulting heap.
Declarations with more than one binding therefore run in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
variable {s t u : Memory} {e : Term} {x : String} {v : V} {xs : List (String × Term)}

def guard (ok : Bool) {A : Type} (next : Task A) : Task A :=
  if ok then next else .blocked "failed statement check"

theorem guarded {A : Type} {p : Task A} {out : A} {ok : Bool} :
    Flow.Runs machine (guard ok p) s out t ↔ ok = true ∧ Flow.Runs machine p s out t := by
  cases ok with
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | false =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨bad,_⟩
      cases bad

def assign (x : String) (e : Term) : Task V :=
  .read fun s => guard (Asi.Call.read s [] x).isSome <|
    (ask e []).bind fun v => .read fun t => .write (Asi.Call.put t x v) (.done v)

theorem written :
    Flow.Runs machine (assign x e) s v t ↔
    (Asi.Call.read s [] x).isSome = true ∧
      ∃ u, Evaluates e [] s (v,u) ∧ t = Asi.Call.put u x v := by
  rw [assign,Flow.Runs.read_iff,guarded,Flow.Runs.bind_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨value,after,run,done⟩
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨after,evaluated.mp run,rfl⟩
  · rintro ⟨after,run,rfl⟩
    exact ⟨_,_,evaluated.mpr run,.read (.write .done)⟩

def initializers : List (String × Term) → Task Unit
  | [] => .done ()
  | (x,e)::xs => (assign x e).bind fun _ => initializers xs

theorem initialized :
    Flow.Runs machine (initializers xs) s () t ↔ Declares xs s t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact .nil
    · intro ok
      cases ok
      exact .done
  | cons pair xs ih =>
    obtain ⟨x,e⟩ := pair
    rw [initializers,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨value,u,one,rest⟩
      obtain ⟨bound,_,run,rfl⟩ := written.mp one
      exact .cons bound run (ih.mp rest)
    · intro ok
      cases ok with
      | cons bound run rest => exact ⟨_,_,written.mpr ⟨bound,_,run,rfl⟩,ih.mpr rest⟩

end JsProof.JSCert.Registered.AsiCall
