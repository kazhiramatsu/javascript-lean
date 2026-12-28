import Test262ArrayEffectsSteps

/-!
Every callback event is backed by a property probe, the invocation
with the receiver and numeric index, an ordered list of effects and
the method's result transition. Preserve the distinction between
SameValue and a truth assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
def Program.species (p : Program) :=
  if p.input.ordinaryCall then ArrayPrepare.species else IteratorMutate.species

def ops (p : Program) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with invoke:=invoke p,allocate:=ArraySpecies.create p.species }

def Program.request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.initial.map Value.primitive⟩

def Capture.accept (v : V) : Capture → Bool
  | .truth => GeneratorMeta.truth v
  | .same d => Properties.same v (.primitive d)
  | _ => true

def Claim.check (h : Memory) (v : V) : Claim → Bool
  | .variableIs name none => (globalValue h name).any GeneratorMeta.truth
  | .variableIs name (some d) =>
    (globalValue h name).any fun actual => Properties.same actual (.primitive d)
  | .property k d =>
    match v with
    | .object i =>
      (Indexed.read h i k).any fun actual => Properties.same actual (.primitive d)
    | _ => false

def observes (p : Program) (r : Trail State) : Bool :=
  match r.result with
  | .normal v => !r.heap.extra.bad && p.capture.accept v && p.checks.all (Claim.check r.heap v)
  | _ => false

def Observed (p : Program) (r : Trail State) :=
  ∃ v, r.result = .normal v ∧ r.heap.extra.bad = false ∧ p.capture.accept v = true ∧
    ∀ x ∈ p.checks, Claim.check r.heap v x = true

variable {p : Program} {h : Memory} {r : Trail State} {ev : ArrayCallback.Event} {fn : Invocation}

theorem via_species {i n out} (hit : (ops p).allocate h i n = some out) :
    ArraySpecies.Creates p.species h i n out := ArraySpecies.create_iff.mp hit

theorem event_body (run : ArrayCallback.Executes (ops p) h p.request r)
    (present : ev ∈ r.events) (called : ev.call = some fn) :
    ∃ q : ArrayCallback.Loop State,
      q.ops = ops p ∧ q.request = p.request ∧
      ∃ prior progress v start out,
        q.probe prior ev.index = some (.normal (some v),start) ∧
        q.callFor progress ev.index v = some fn ∧ Called p start fn out := by
  cases run with
  | typeError | thrown => cases present
  | ready prep visits =>
    obtain ⟨prior,progress,_,tick,_,_,ran,rfl⟩ := visits.locate present
    obtain ⟨v,start,out,read,seen,exec,_⟩ := ArrayCallback.actual_invocation ran called
    obtain ⟨a,b⟩ := BranchScripts.same_request prep
    rw [a] at exec
    exact ⟨_,a,b,prior,progress,v,start,out,read,seen,invoked exec⟩

theorem observed_iff : observes p r = true ↔ Observed p r := by
  unfold Observed
  cases answer : r.result with
  | normal v =>
    rw [observes,answer,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all]
    constructor
    · rintro ⟨⟨good,yes⟩,all⟩
      exact ⟨v,rfl,good,yes,all⟩
    · rintro ⟨w,eq,good,yes,all⟩
      cases eq
      exact ⟨⟨good,yes⟩,all⟩
  | _ =>
    rw [observes,answer]
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad

theorem asserted {i k d}
    (ok : Claim.check h (.object i) (.property k d) = true) :
    ∃ v, Get IteratorCells.invoke h i k (.object i) h.nodes.length (.normal v,h) ∧
      Properties.same v (.primitive d) = true := by
  rw [Claim.check] at ok
  cases hit : Indexed.read h i k with
  | none => rw [hit] at ok; cases ok
  | some v =>
    rw [hit] at ok
    exact ⟨v,Indexed.get_data hit _,ok⟩
end JsProof.Test262.ArrayEffects
