import JModelJSONCallbackCall

/-!
Carry bindings and successful mutations across every statement.
A thrown object and a native TypeError take separate observation paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONCallbackFile
open Test262 JSONCallback Objects
open AsyncMachine (Ends)
open JSONCallbackCall (read invoke read_iff)
open JSONMethodState (Harness)

inductive Move : JSONCallback.Statement → World → World → Prop where
  | decl : localValue s name = none → Ends (read expr) s v t →
      Move (.decl name expr) s (bindName t name v)
  | edit : Ends (ImmutableMachine.ask (fun h => localValue h name)) s (.object i) s →
      Ends (read expr) s v u → Changed u i v mutation t → Move (.edit name mutation expr) s t
  | same : Ends (invoke args) s (.normal txt) t → Move (.test args (.same txt)) s t
  | userError : Ends (invoke args) s (.throwValue (.object i)) t → Harness t.heap i →
      Move (.test args .userError) s t
  | typeError : Ends (invoke args) s .typeError t → Move (.test args .typeError) s t

theorem move {x s t} : Move x s t ↔ JSONCallback.Step s x t := by
  constructor
  · intro h
    cases h with
    | decl free expr => exact .decl ⟨free,_,_,read_iff.mp expr,rfl⟩
    | edit get expr put =>
      exact .edit ⟨_,_,_,(ImmutableMachine.query.mp get).1,read_iff.mp expr,put⟩
    | same ok => exact .same (JSONCallbackCall.called.mp ok)
    | userError ok typed => exact .userError (JSONCallbackCall.called.mp ok) typed
    | typeError ok => exact .typeError (JSONCallbackCall.called.mp ok)
  · intro h
    cases h with
    | decl spec =>
      obtain ⟨free,_,_,expr,rfl⟩ := spec
      exact .decl free (read_iff.mpr expr)
    | edit spec =>
      obtain ⟨_,_,_,get,expr,put⟩ := spec
      exact .edit (ImmutableMachine.query.mpr ⟨get,rfl⟩) (read_iff.mpr expr) put
    | same ok => exact .same (JSONCallbackCall.called.mpr ok)
    | userError ok typed => exact .userError (JSONCallbackCall.called.mpr ok) typed
    | typeError ok => exact .typeError (JSONCallbackCall.called.mpr ok)

theorem sequence {s xs t} : JSONSeries.Trace Move s xs t ↔ Sequence s xs t := by
  refine JSONCommands.steps (next := fun x i j => JSONCallback.Step i x j) move ?_ ?_
  · intros
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro h
      cases h with
      | cons a b => exact ⟨_,a,b⟩
    · rintro ⟨_,a,b⟩; exact .cons a b

def Evidence (p : JSONCallback.Program) := JSONSeries.Covered Move initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p := exists_congr fun _ => sequence

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONCallback.Pass strict src ↔ Accepted sys s JSONCallback.lexAll JSONCallback.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONCallbackFile
