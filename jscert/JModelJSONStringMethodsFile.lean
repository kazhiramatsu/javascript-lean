import JModelJSONCommands
import Test262JSONStringMethods

/-!
Install a real method before using ordinary Set on the specified
receiver. JSON argument expressions can allocate more functions. The
error path preserves the identity of a thrown harness object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONStringMethodsFile
open Test262 Objects JSONStringMethods
open JSONMethodState (expression initial install getter Harness)
open JSONMethodHooks (ops)
open AsyncMachine (Ends)

def call (a : JSONStringMethods.Args) := JSONCommands.call expression ops 64 0 a.value a.replacer a.space

theorem called {a s out} : JSONEffect.Emit (call a) s out ↔ Called s a out :=
  JSONCommands.apply_call

inductive Check (s : JSONMethodState.State) (a : JSONStringMethods.Args) : Want → JSONMethodState.State → Prop where
  | typeError : Ends (call a) s .typeError t → Check s a .typeError t
  | same : Ends (call a) s (.normal text) t → Check s a (.same text) t
  | binding : Ends (call a) s (.normal v) t → localBinding t name = some (asValue v) →
      Check s a (.binding name) t
  | compare : Ends (call a) s (.normal v) t → Ends (call b) t (.normal v) u → Check s a (.other b) u
  | throws {err : ObjectId} :
      Ends (call a) s (.throwValue (.object err)) t → Harness t err → Check s a .userError t

theorem checked {s a w t} : Check s a w t ↔ Observed s a w t := by
  constructor
  · intro h
    cases h with
    | typeError e => exact .typeError (called.mp e)
    | same val => exact .text (called.mp val)
    | binding val got => exact .binding (called.mp val) got
    | compare l r => exact .other (called.mp l) (called.mp r)
    | throws e fresh => exact .userError (called.mp e) fresh
  · intro h
    cases h with
    | typeError e => exact .typeError (called.mpr e)
    | text val => exact .same (called.mpr val)
    | binding val got => exact .binding (called.mpr val) got
    | other l r => exact .compare (called.mpr l) (called.mpr r)
    | userError e fresh => exact .throws (called.mpr e) fresh

def set (i : ObjectId) (k : Key) (f : ObjectId) :
    JSONEffect.Op JSONMethodState.Info Bool :=
  JSONEffect.lift fun h => Objects.set getter h i k (.object f) (.object i) h.nodes.length

inductive Move : JSONStringMethods.Statement → JSONMethodState.State → JSONMethodState.State → Prop where
  | declare : localBinding s name = none → Ends (JSONCommands.operand expression expr) s v t →
      Move (.declare name expr) s (JSONStringMethods.bind t name v)
  | override : localBinding s name = some (.object i) →
      Ends (.action (fun h => some (install h body)) "new method") s f t →
      Ends (set i k f) t (.normal true) u → Move (.override name k body) s u
  | test : Check s a w t → Move (.test a w) s t

theorem move {x s t} : Move x s t ↔ JSONStringMethods.Step s x t := by
  constructor
  · intro h
    cases h with
    | declare free read => exact .declare free (ImmutableMachine.action.mp read)
    | override loc fn ok =>
      exact .override loc (Option.some.inj (ImmutableMachine.action.mp fn))
        (Objects.set_iff.mpr (ImmutableMachine.action.mp ok))
    | test ok => exact .test (checked.mp ok)
  · intro h
    cases h with
    | declare free read => exact .declare free (ImmutableMachine.action.mpr read)
    | override loc fn ok =>
      exact .override loc (ImmutableMachine.action.mpr (congrArg some fn))
        (ImmutableMachine.action.mpr (Objects.set_iff.mp ok))
    | test ok => exact .test (checked.mpr ok)

theorem sequence {s xs t} : JSONSeries.Trace Move s xs t ↔ Sequence s xs t := by
  refine JSONCommands.steps (next := fun x i j => JSONStringMethods.Step i x j) move ?_ ?_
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

def Evidence (p : JSONStringMethods.Program) := JSONSeries.Covered Move initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p := exists_congr fun _ => sequence

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringMethods.Pass strict src ↔ Accepted sys s JSONStringMethods.lexAll JSONStringMethods.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONStringMethodsFile
