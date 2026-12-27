import Test262SpeciesProbeRead
import Test262SpeciesProbeEffects

/-! The harness call, declaration sequence and species assignment all
precede the method. The assertion values do not influence these steps.
The evaluator checks the premises of the method rejection theorems.
The trace soundness theorem derives the actual method call from them. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProbes
open Objects
open DescriptorScripts (guard_then)

def Counter.declarations (c : Counter) : List SpeciesScripts.Statement :=
  [.assign true c.name (.scalar (.constant (.whole false c.start))),
   .assign true c.callback (.routine 0 (.add c.name c.amount))]

def Action.declarations : Action → List SpeciesScripts.Statement
  | .edit _ => []
  | .map c _ | .filter c _ => c.declarations

def Program.declarations (p : Program) : List SpeciesScripts.Statement :=
  .assign true p.source (.array p.items false) ::
    p.action.declarations ++ [.write (.name p.source) ArraySpecies.ctorKey (.record none)]

def Program.assign (p : Program) : Option Realm := do
  let h ← SpeciesScripts.execute initial p.declarations
  let ctor ← SpeciesScripts.Reference.resolve h (.ctor p.source)
  let fn ← p.assigned.resolve h
  guard (fn == p.queried.native.id)
  SpeciesScripts.own h ctor ArraySpecies.speciesKey (.object fn)

def Assigned (p : Program) (h : Realm) : Prop :=
  ∃ t ctor, SpeciesScripts.Sequence initial p.declarations t ∧
    SpeciesScripts.Reference.resolve t (.ctor p.source) = some ctor ∧
    p.assigned.resolve t = some p.queried.native.id ∧
    SpeciesScripts.own t ctor ArraySpecies.speciesKey (.object p.queried.native.id) = some h

variable {p : Program} {h t : Realm}

theorem assign_iff : p.assign = some h ↔ Assigned p h := by
  constructor
  · intro ok
    obtain ⟨t,declared,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ctor,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨fn,seen,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨same,stored⟩ := guard_then.mp rest
    have bound : fn = p.queried.native.id := Nat.eq_of_beq_eq_true same
    subst fn
    exact ⟨_,_,SpeciesScripts.execute_iff.mp declared,found,seen,stored⟩
  · rintro ⟨t,ctor,declared,found,seen,stored⟩
    refine Assign.bind_some_iff.mpr ⟨_,SpeciesScripts.execute_iff.mpr declared,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr ⟨_,seen,?_⟩⟩
    exact guard_then.mpr ⟨Nat.beq_refl _,stored⟩

theorem Assigned.unique (first : Assigned p h) (second : Assigned p t) : h = t :=
  Option.some.inj ((assign_iff.mpr first).symm.trans (assign_iff.mpr second))

theorem Assigned.independent (done : Assigned p h) (ans : Bool) (kind : SpeciesScripts.Fault) :
    Assigned {p with answer := ans, fault := kind} h := done

def Action.ready (h : Realm) : Action → Bool
  | .edit _ => true
  | .map c _ | .filter c _ => (SpeciesScripts.lookup h c.callback).any (SpeciesScripts.callable h)

def Action.post (h : Realm) : Action → Option Bool
  | .edit _ => some true
  | .map c n | .filter c n =>
    SpeciesScripts.Observation.check h (.same c.name (.constant (.whole false n)))

def Program.run (p : Program) : Option Realm := do
  let answer ← query p.queried
  guard (answer == p.answer)
  let h ← p.assign
  let source ← SpeciesScripts.objectNamed h p.source
  let _ ← gate h source p.queried.native.id
  guard (p.action.ready h)
  guard (SpeciesScripts.matchesError h p.fault .typeError)
  guard (← p.action.post h)
  return h

structure Runs (p : Program) (h : Realm) : Prop where
  helper : Constructors.HelperReturns (.method p.queried.native.method) p.answer
  assignment : Assigned p h
  input : ∃ source x, SpeciesScripts.objectNamed h p.source = some source ∧
    gate h source p.queried.native.id = some x
  ready : p.action.ready h = true
  fault : SpeciesScripts.matchesError h p.fault .typeError = true
  observed : p.action.post h = some true

theorem run_iff : p.run = some h ↔ Runs p h := by
  constructor
  · intro ok
    obtain ⟨answer,seen,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨same,rest⟩ := guard_then.mp rest
    have eq : answer = p.answer := eq_of_beq same
    rw [eq] at seen
    obtain ⟨t,bound,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨source,name,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨x,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨ready,rest⟩ := guard_then.mp rest
    obtain ⟨fault,rest⟩ := guard_then.mp rest
    obtain ⟨b,observed,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨rfl,finish⟩ := guard_then.mp rest
    cases finish
    exact ⟨probe_exact.mp seen,assign_iff.mp bound,⟨_,_,name,read⟩,ready,fault,observed⟩
  · intro ok
    obtain ⟨source,x,name,read⟩ := ok.input
    refine Assign.bind_some_iff.mpr ⟨_,probe_exact.mpr ok.helper,guard_then.mpr ⟨?_,?_⟩⟩
    · cases p.answer <;> rfl
    refine Assign.bind_some_iff.mpr ⟨_,assign_iff.mpr ok.assignment,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,name,Assign.bind_some_iff.mpr ⟨_,read,?_⟩⟩
    refine guard_then.mpr ⟨ok.ready,guard_then.mpr ⟨ok.fault,?_⟩⟩
    exact Assign.bind_some_iff.mpr ⟨_,ok.observed,rfl⟩

def check (p : Program) : Bool := valid p && p.run.isSome
def Completes (p : Program) : Prop := valid p = true ∧ ∃ h, Runs p h

theorem check_iff : check p = true ↔ Completes p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨closed,ok⟩
    cases seen : p.run with
    | none => rw [seen] at ok;cases ok
    | some h => exact ⟨closed,h,run_iff.mp seen⟩
  · rintro ⟨closed,_,ok⟩
    rw [run_iff.mpr ok]
    exact ⟨closed,rfl⟩

end JsProof.Test262.SpeciesProbes
