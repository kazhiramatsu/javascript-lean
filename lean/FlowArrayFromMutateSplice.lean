import FlowArrayFromMutateWrites
import FlowClassEditRun

/-! The deletion callback splices the last index. Species allocation
happens before the moves, deletion and final length assignment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}

open IteratorCellsComposition (mapping mapping_ok)
open Flow.FromPlan (object)

def speciesMethods : Flow.SpeciesChoice.Methods IteratorCells.State Empty Empty :=
  {IteratorCellsComposition.methods with
    isArray := fun j => require (j = source) (.done (.normal true))}

theorem species_ok : Flow.SpeciesChoice.Models machine speciesMethods species where
  isArray j := by
    intro h v t
    rw [Flow.Linear.runs_iff]
    dsimp only [speciesMethods,species,require]
    by_cases ok : j = source
    · rw [ite_eq_left ok,ite_eq_left ok]; rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl
  get := IteratorCellsComposition.methods_ok.get
  fresh := IteratorCellsComposition.methods_ok.fresh
  construct := IteratorCellsComposition.methods_ok.construct

def edits : Flow.EditSchedule.Methods IteratorCells.State Empty Empty where
  base := (mapping .undef).base
  allocate := Flow.SpeciesChoice.create speciesMethods species
  create := Flow.FromPlan.arrayDefine
  put := put
  erase := remove

theorem edit_models : Flow.EditSchedule.Models machine edits edit where
  base := (mapping_ok .undef).base
  allocate := Flow.SpeciesChoice.create_iff species_ok
  create := (mapping_ok .undef).create
  put i k x := by
    intro h a t
    rw [Flow.Linear.runs_iff,edits,put_eq]; rfl
  erase i k := by
    intro h a t
    rw [Flow.Linear.runs_iff,edits,remove_eq]; rfl

def splice : Code Memory Unit :=
  (Flow.IndexedRead.read source lengthKey).bind fun
    | .primitive (.number n) => fetch (sum n (.ofInt (-1))) fun start =>
      (object (Flow.EditSchedule.invoke edits (spliceAt start) 12)).bind fun _ => .done ()
    | _ => .blocked "unsupported source length"

theorem splice_iff : Runs machine splice h () t ↔ IteratorMutate.splice h = some t := by
  rw [splice,Runs.bind_iff,IteratorMutate.splice]
  constructor
  · rintro ⟨value,mid,got,next⟩
    obtain ⟨read,rfl⟩ := Flow.IndexedRead.read_iff.mp got
    rw [read]
    cases value with
    | primitive d =>
      cases d with
      | number old =>
        dsimp only [Bind.bind,Option.bind]
        dsimp only at next
        cases hit : sum old (.ofInt (-1)) with
        | none => rw [hit] at next; cases next
        | some start =>
          rw [hit] at next
          obtain ⟨i,u,did,done⟩ := Runs.bind_iff.mp next
          cases done
          rw [Flow.FromPlan.object_iff,Flow.EditSchedule.invoke_iff edit_models _ _] at did
          dsimp only at did
          dsimp only [Bind.bind,Option.bind]
          rw [did]
          rfl
      | _ => cases next
    | _ => cases next
  · intro ran
    obtain ⟨value,read,more⟩ := Objects.Assign.bind_some_iff.mp ran
    refine ⟨value,h,Flow.IndexedRead.read_iff.mpr ⟨read,rfl⟩,?_⟩
    cases value with
    | primitive d =>
      cases d with
      | number old =>
        obtain ⟨start,hit,next⟩ := Objects.Assign.bind_some_iff.mp more
        obtain ⟨⟨status,mid⟩,did,last⟩ := Objects.Assign.bind_some_iff.mp next
        cases status with
        | normal v =>
          cases v with
          | object i =>
            cases last
            dsimp only
            rw [hit]
            exact Runs.bind_iff.mpr ⟨i,t,Flow.FromPlan.object_iff.mpr
              ((Flow.EditSchedule.invoke_iff edit_models _ _).mpr did),.done⟩
          | _ => cases last
        | _ => cases last
      | _ => cases more
    | _ => cases more

end JsProof.Test262.IteratorMutateComposition
