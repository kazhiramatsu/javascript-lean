import JModelIteratorConsumerStart
import Test262IteratorInputs

/-!
Set up a local before evaluating requests. Keep the exact heap, shared binding and initial symbol pool.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
def create (p : ObjectId) (items : List Values.Datum) : Code Memory V :=
  (FromClient.allocate {prototype := some p}).bind fun i =>
    .read fun t => .write (IteratorTrace.sequence t i items) (.done (.object i))

theorem create_eq (p : ObjectId) (items : List Values.Datum) (h : Memory) :
    effect (create p items) h = some (IteratorStream.create h p items) := rfl

def custom : Code Memory V :=
  IteratorConsumerVM.beginClass.bind fun cls =>
    (IteratorLimits.construct cls).bind fun
      | .normal v => .done v
      | _ => .blocked "iterator construction failed"

theorem custom_eq (h : Memory) :
    effect custom h = IteratorInputs.classObject h := by
  rw [custom,sequence,IteratorConsumerVM.beginClass,sequence,FromClient.derive_eq,
    IteratorInputs.classObject]
  cases IteratorShape.derive h with
  | none => rfl
  | some w =>
    obtain ⟨cls,t⟩ := w
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect,Flow.Linear.lookup]
    cases IteratorShape.readPrototype t cls with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases t.node p with
      | none => rfl
      | some obj =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
        rw [sequence,IteratorLimits.construct_eq]
        cases IteratorShape.construct _ (some cls) with
        | none => rfl
        | some out => obtain ⟨e,u⟩ := out; cases e <;> rfl

def initial : IteratorApply.Env := ⟨IteratorInputs.start,none,[]⟩

def localize (p : Code Memory V) : Code IteratorApply.Env Unit :=
  (heap.embed p).bind fun v => .read fun s => .write {s with localValue := some v} (.done ())

def setup : IteratorInputs.Local → Code IteratorApply.Env Unit
  | .none => .done ()
  | .array => localize (create IteratorStream.listProto [])
  | .custom => localize custom

theorem localize_iff {p : Code Memory V} :
    Ends (localize p) initial () s ↔
      ∃ v h, Ends p IteratorInputs.start v h ∧ (⟨h,some v,[]⟩ : IteratorApply.Env) = s := by
  rw [localize,AsyncMachine.bind]
  constructor
  · rintro ⟨v,t,ran,last⟩
    obtain ⟨h,made,rfl⟩ := IteratorApply.embedded.mp ran
    rw [relation,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at last
    exact ⟨v,h,made,last.2⟩
  · rintro ⟨v,h,made,rfl⟩
    exact ⟨v,⟨h,none,[]⟩,IteratorApply.embedded.mpr ⟨h,made,rfl⟩,
      relation.mpr (.read (.write .done))⟩

theorem setup_iff {pre : IteratorInputs.Local} :
    Ends (setup pre) initial () s ↔ IteratorInputs.beginScript pre = some s := by
  cases pre with
  | none =>
    rw [setup,relation,Flow.Runs.done_iff,and_iff_right rfl,IteratorInputs.beginScript,
      Option.some.injEq]
    rfl
  | array =>
    rw [setup,localize_iff]
    constructor
    · rintro ⟨v,h,made,rfl⟩
      rw [relation,Flow.Linear.runs_iff,create_eq] at made
      unfold IteratorInputs.beginScript IteratorInputs.emptyIterator
      rw [Option.some.inj made]
    · intro hit; cases hit; exact ⟨_,_,Flow.Linear.trace_iff.mpr rfl,rfl⟩
  | custom =>
    rw [setup,localize_iff,IteratorInputs.beginScript]
    constructor
    · rintro ⟨v,h,made,rfl⟩
      rw [relation,Flow.Linear.runs_iff,custom_eq] at made
      rw [made]
      rfl
    · intro hit
      obtain ⟨⟨v,h⟩,made,eq⟩ := Assign.bind_some_iff.mp hit
      cases eq
      exact ⟨v,h,Flow.Linear.trace_iff.mpr ((custom_eq _).trans made),rfl⟩

end JsProof.JSCert.Registered.IteratorInputVM
