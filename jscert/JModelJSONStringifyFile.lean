import JModelJSONCommands
import Test262JSONStringify

/-!
Local declarations and updates run on the same graph. Both sides of a
comparison stringify their inputs in order, inheriting all allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONStringifyFile
open Test262 Objects JSONStringify
open JSONStringRealm (initial localValue wrapped callable ops)
open JSONStringValue (evaluate)
open AsyncMachine (Ends)

def call (a : JSONStringify.Args) := JSONCommands.call evaluate ops 64 0 a.value a.replacer a.space

theorem called {a s out} : JSONEffect.Emit (call a) s out ↔ Called s a out :=
  JSONCommands.apply_call

inductive Check (s : JSONStringRealm.State) (a : JSONStringify.Args) : Want → JSONStringRealm.State → Prop where
  | typeError : Ends (call a) s .typeError t → Check s a .typeError t
  | same : Ends (call a) s (.normal text) t → Check s a (.same text) t
  | binding : Ends (call a) s (.normal v) t → localValue t name = some (asValue v) →
      Check s a (.binding name) t
  | compare : Ends (call a) s (.normal v) t → Ends (call b) t (.normal v) u → Check s a (.other b) u

theorem checked {s a w t} : Check s a w t ↔ Observed s a w t := by
  constructor
  · intro h
    cases h with
    | typeError e => exact .typeError (called.mp e)
    | same val => exact .text (called.mp val)
    | binding val got => exact .binding (called.mp val) got
    | compare l r => exact .other (called.mp l) (called.mp r)
  · intro h
    cases h with
    | typeError e => exact .typeError (called.mpr e)
    | text val => exact .same (called.mpr val)
    | binding val got => exact .binding (called.mpr val) got
    | other l r => exact .compare (called.mpr l) (called.mpr r)

inductive Move : JSONStringify.Statement → JSONStringRealm.State → JSONStringRealm.State → Prop where
  | define : localValue s name = none → Ends (JSONCommands.operand evaluate expr) s v t →
      Move (.bind name expr) s { t with extra := { t.extra with locals := (name,v)::t.extra.locals }}
  | update {access : JSONStringify.Property} :
      localValue s name = some (.object i) → callable s i = false → wrapped s i = none →
      Ends (ImmutableMachine.ask access.key) s k s →
      Ends (JSONCommands.operand evaluate expr) s v t →
      Ends (ImmutableMachine.put (fun h => JSONForwardWrite.store h i k v)) t () u →
      Move (.update name access expr) s u
  | test : Check s a w t → Move (.test a w) s t

theorem move {x s t} : Move x s t ↔ JSONStringify.Step s x t := by
  constructor
  · intro h
    cases h with
    | define free read => exact .bind free (ImmutableMachine.action.mp read)
    | update loc plain box access eval save =>
      exact .update loc plain box (ImmutableMachine.query.mp access).1
        (ImmutableMachine.action.mp eval) (ImmutableMachine.update.mp save)
    | test ok => exact .test (checked.mp ok)
  · intro h
    cases h with
    | bind free read => exact .define free (ImmutableMachine.action.mpr read)
    | update loc plain box access eval save =>
      exact .update loc plain box (ImmutableMachine.query.mpr ⟨access,rfl⟩)
        (ImmutableMachine.action.mpr eval) (ImmutableMachine.update.mpr save)
    | test ok => exact .test (checked.mpr ok)

theorem sequence {s xs t} : JSONSeries.Trace Move s xs t ↔ Sequence s xs t := by
  refine JSONCommands.steps (next := fun x i j => JSONStringify.Step i x j) move ?_ ?_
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

def Evidence (p : JSONStringify.Program) := JSONSeries.Covered Move initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p := exists_congr fun _ => sequence

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringify.Pass strict src ↔ Accepted sys s JSONStringify.lexAll JSONStringify.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONStringifyFile
