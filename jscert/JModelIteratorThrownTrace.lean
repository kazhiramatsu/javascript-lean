import JModelIteratorThrownCall

/-!
The outer field is read in the suspended helper state and again in the heap returned by the throw. The thrown object is the receiver of the constructor lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorObserved (Field Created Received data_iff property_iff)
open IteratorInputs (callback)

theorem inspected :
    Field false call h i closedKey (on flag) ↔ IteratorClosure.Inspected call h i (some flag) :=
  property_iff

theorem inspect_iff :
    Field true call h i closedKey (on flag) ↔ IteratorClosure.inspect h i (some flag) = true := by
  rw [data_iff,IteratorClosure.inspect,decide_eq_true_iff]
  constructor
  · intro got
    rw [IteratorClosure.readClosed,got]
    rfl
  · intro ok
    obtain ⟨v,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive d => cases d <;> cases last; exact hit
    | _ => cases last

def Trace (fixed : Bool) (p : IteratorInnerThrow.Program) (u : Memory) :=
  ∃ l h j t error, PreparedLayout fixed p.field l h ∧
    Created fixed (context l p) .flatMap h l.outer (.object callback) j t ∧
    Field fixed (hooks l p).call t l.outer closedKey (on p.before) ∧
    Received fixed (hooks l p) t j .next (.throwValue (.object error),u) ∧ p.custom = true ∧
    Field fixed (hooks l p).call u error (key "constructor") (.object l.error) ∧
    Field fixed (hooks l p).call u l.outer closedKey (on p.after)

theorem checked : Trace false p u ↔ IteratorInnerThrow.Checked p u :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr prepared (and_congr IteratorObserved.began
      (and_congr inspected (and_congr IteratorObserved.received
        (and_congr Iff.rfl (and_congr property_iff inspected)))))

theorem project (ok : Trace true p u) : Trace false p u := by
  obtain ⟨l,h,j,t,e,made,began,before,asked,valid,which,after⟩ := ok
  exact ⟨l,h,j,t,e,weaker made,IteratorObserved.created began,IteratorObserved.weaken before,
    IteratorObserved.asked asked,valid,IteratorObserved.weaken which,IteratorObserved.weaken after⟩

theorem changed (ok : Trace fixed p u) (neq : p.before ≠ p.after) :
    ∃ l j t e, t ≠ u ∧
      Received fixed (hooks l p) t j .next (.throwValue (.object e),u) ∧
      Field fixed (hooks l p).call u e (key "constructor") (.object l.error) := by
  obtain ⟨l,h,j,t,e,_,_,before,asked,_,which,after⟩ := ok
  refine ⟨l,j,t,e,?_,asked,which⟩
  intro eq
  subst t
  apply neq
  have same : on p.before = on p.after := by
    cases fixed with
    | false =>
      have hit := (AsyncMachine.unique (IteratorProperty.loaded.mpr (property_iff.mp before))
        (IteratorProperty.loaded.mpr (property_iff.mp after))).1
      exact Objects.Completion.normal.inj hit
    | true => exact Option.some.inj ((data_iff.mp before).symm.trans (data_iff.mp after))
  exact Values.Datum.flag.inj (Objects.Value.primitive.inj same)

end JsProof.JSCert.Registered.IteratorThrown
