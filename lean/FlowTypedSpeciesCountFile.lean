import FlowTypedSpeciesCountObserve
import FlowTypedSpeciesInstall
import FlowTypedSpeciesVisits

/-! The assertions inspect the arguments on the heap produced by the
constructor. The two-length trial repeats its operation independently
on the same input with each specified destination length. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesCountComposition
open TypedSpecies (Memory original customId outputBuffer)
open TypedSpeciesCount
open TypedSpeciesComposition (Code Loop idle)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Prepared)
open ByteConversions (Column)
open Objects.ArrayCallback (Method Invocation)
open Objects.DataViews (Bytes)
open Flow.Linear (machine effect fetch require)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {h t : Memory} {u z : Loop} {fn : Body} {m : Method} {xs : Column}
open TypedSpeciesRegionArgs (capture stored)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpeciesComposition (allocate allocate_iff transfer realizes matches_image)
variable {n needed : Nat} {op : Operation} {ys : Column}
open Objects.TypedArrays.Species (number)
variable {arity : Nat} {task : TypedSpeciesCount.Task} {p : TypedSpeciesCount.Program}

def readBack (proto arity count : Nat) : Code Unit :=
  .read fun h => match h.extra.calls with
  | [⟨_,_,args⟩] =>
      let obj := Objects.Arguments.visible proto args
      require (obj.own Objects.Assign.lengthKey = some (Objects.Arguments.size arity)) <|
        require (obj.own (Objects.Assign.indexKey 0) = some (.fresh (number count))) (.done ())
  | _ => .blocked "expected one arguments object"

def Checked (arity count : Nat) :=
  let h := capture (callArgs count) stored
  ∀ proto, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (readBack proto arity count) h)
    (Flow.VM.start (.done ()) h)

theorem read_iff {proto : Nat} :
    Flow.Runs machine (readBack proto arity needed) (capture (callArgs needed) stored) ()
      (capture (callArgs needed) stored) ↔
    (Objects.Arguments.visible proto (callArgs needed)).own Objects.Assign.lengthKey =
      some (Objects.Arguments.size arity) ∧
    (Objects.Arguments.visible proto (callArgs needed)).own (Objects.Assign.indexKey 0) =
      some (.fresh (number needed)) := by
  rw [readBack,Flow.Runs.read_iff]
  let obj := Objects.Arguments.visible proto (callArgs needed)
  change Flow.Runs machine (require (A := Unit)
    (obj.own Objects.Assign.lengthKey = some (Objects.Arguments.size arity))
    (require (obj.own (Objects.Assign.indexKey 0) = some (.fresh (number needed))) (.done ()))) _ _ _ ↔ _
  rw [Flow.Linear.require_iff,Flow.Linear.require_iff]
  exact ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,.done⟩⟩

theorem checked_iff : Checked arity needed ↔ Captured arity needed := by
  constructor
  · intro all
    have check := fun proto => read_iff.mp (Flow.VM.execution_iff.mp (all proto))
    exact ⟨TypedSpeciesRegionArgs.instance_of _,rfl,fun p => (check p).1,fun p => (check p).2⟩
  · intro cap proto
    exact Flow.VM.execution_iff.mpr (read_iff.mpr ⟨cap.countRead proto,cap.elementRead proto⟩)

def Tests (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) : TypedSpeciesCount.Task → Prop
  | .captured op arity count => Seen a k f le mem op count count ∧ Checked arity count
  | .varying x y => trial a k f le mem x ∧ trial a k f le mem y

theorem tests_iff (ready : Prepared a.sample k f le mem) :
    Tests a k f le mem task ↔ Executed a k f le mem task := by
  constructor
  · intro run
    cases task with
    | captured => exact .capture ((seen_iff ready).mp run.1) (checked_iff.mp run.2)
    | varying => exact .lengths ((trial_iff ready).mp run.1) ((trial_iff ready).mp run.2)
  · intro done
    cases done with
    | capture made reads => exact ⟨(seen_iff ready).mpr made,checked_iff.mpr reads⟩
    | lengths x y => exact ⟨(trial_iff ready).mpr x,(trial_iff ready).mpr y⟩

def Passed (p : TypedSpeciesCount.Program) :=
  TypedSpeciesRegistration.Registered ∧
    TypedSpeciesComposition.Complete p.source (fun k f le mem => Tests p.source k f le mem p.task) false

theorem passed_iff : Passed p ↔ TypedSpeciesCount.Passed p :=
  and_congr TypedSpeciesRegistration.registered_iff
    (TypedSpeciesComposition.complete_iff fun _ _ _ _ ready => tests_iff ready)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesCount.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesCount.Tokens}
    {p : TypedSpeciesCount.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesCount.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesCountComposition
