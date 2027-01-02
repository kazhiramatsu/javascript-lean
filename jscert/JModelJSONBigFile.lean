import JModelJSONBigHook
import Test262JSONBigIntRealm

/-!
Both local and foreign parsing profiles require separate strict and
sloppy executions. No assumption that these executions have identical
counter histories or heaps is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONBigFile
open Test262 JSONBigInt Objects
open AsyncMachine (Ends)
open JSONCommands (operand)

inductive Move (strict : Bool) : JSONBigInt.Statement → JSONBigInt.State → JSONBigInt.State → Prop where
  | define : JSONBigHook.Setup s origin body t → Move strict (.define origin body) s t
  | decl : Ends (operand evaluate expr) s v t → Move strict (.decl name expr) s (JSONBigInt.bind t name v)
  | reset : Move strict (.reset n) s (JSONBigInt.reset s n)
  | count : Ends (ImmutableMachine.ask (fun t : JSONBigInt.State => t.extra.counter)) s n s →
      Move strict (.count n) s s
  | same : Ends (operand evaluate expr) s v t →
      JSONEffect.Emit (JSONBigHook.serialize strict v r) t (.normal (some txt),u) →
      Move strict (.test expr r (.same txt)) s u
  | typeError : Ends (operand evaluate expr) s v t →
      JSONEffect.Emit (JSONBigHook.serialize strict v r) t (.typeError,u) →
      Move strict (.test expr r .typeError) s u

theorem move {strict x s t} : Move strict x s t ↔ JSONBigInt.Step strict s x t := by
  constructor
  · intro h
    cases h with
    | define installed => exact .define (JSONBigHook.setup.mp installed)
    | decl eval => exact .decl (ImmutableMachine.action.mp eval)
    | reset => exact .reset
    | count n => exact .count (ImmutableMachine.query.mp n).1
    | same eval result => exact .same (ImmutableMachine.action.mp eval) (JSONBigHook.serialized.mp result)
    | typeError eval err => exact .typeError (ImmutableMachine.action.mp eval) (JSONBigHook.serialized.mp err)
  · intro h
    cases h with
    | define installed => exact .define (JSONBigHook.setup.mpr installed)
    | decl eval => exact .decl (ImmutableMachine.action.mpr eval)
    | reset => exact .reset
    | count n => exact .count (ImmutableMachine.query.mpr ⟨n,rfl⟩)
    | same eval result => exact .same (ImmutableMachine.action.mpr eval) (JSONBigHook.serialized.mpr result)
    | typeError eval err => exact .typeError (ImmutableMachine.action.mpr eval) (JSONBigHook.serialized.mpr err)

theorem sequence {strict s xs t} : JSONSeries.Trace (Move strict) s xs t ↔ Sequence strict s xs t := by
  refine JSONCommands.steps (next := fun x i j => JSONBigInt.Step strict i x j) move ?_ ?_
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


def Evidence (p : JSONBigInt.Program) := ∀ strict, JSONSeries.Covered (Move strict) initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  forall_congr' fun _ => exists_congr fun _ => sequence

theorem separate (z : Int) :
    let (i,t) := box .foreign initial z
    ∃ u, JSONBigHook.Setup t .current .display u ∧
      ∀ hooks : Calls JSONBigInt.Info, Ends (JSONEffect.lift (fun h =>
        Objects.get hooks h i hookKey (.object i) 3)) u (.normal .undef) u := by
  obtain ⟨u,put,read⟩ := JSONBigIntRealm.unaffected z
  exact ⟨_,JSONBigHook.setup.mpr (installed put),
    fun c => ImmutableMachine.action.mpr (get_iff.mp (read c))⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONBigInt.Pass strict src ↔ Accepted sys s JSONBigInt.lexAll JSONBigInt.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

theorem foreign {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONBigIntRealm.Pass strict src ↔ Accepted sys s JSONBigIntRealm.lexAll JSONBigIntRealm.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONBigFile
