import FlowTypedSetContentEffect
import FlowTypedTransferBatch

/-! Allocate once per source visit and byte order. Retain the same
source witness across the nested product of targets and factories. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContentComposition
open TypedSetContent
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetCopy (slots load fresh merge)
open TypedStaticStore (record layout)
open TypedSetTablesComposition (Created created_iff Moved moved_iff)
open TypedSetGateComposition (Linked linked_iff)
open Flow.Linear (Code)
open Flow.TypedTransfer (Execution execution_iff rawPort raw_models)
open DataViewFlow (Trace)
open Values (Datum)
open Objects.DataViews (Bytes)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Datum} {k : Family} {m : Mode}
  {f g : Factory} {e d : Element} {p : TypedSetContent.Program} {flags : Features}
open TypedArrayVisits (table expected all_steps)
open TypedSetTables (Supply)
open TypedArraySetup (factories)

def allocate (x : Datum) (le : Bool) (f : Factory) (e : Element) : Code Unit Unit :=
  (TypedFill.prepare (Supply.factory.example [x]) e (Supply.factory.select f) le).bind
    fun _ => .done ()

theorem allocated (created : Created .factory [x] e f le h) : Trace (allocate x le f e) () () () := by
  obtain ⟨_,ran,_⟩ := created.2.1
  rw [allocate,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  exact ⟨_,(),Flow.VM.execution_iff.mp ran,.done⟩

def Sweep (step : Factory → Element → Code Unit Unit) (side : Element → Factory → Prop)
    (kinds : List Element) (fs : List Factory) :=
  Trace (table step kinds fs) () (expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, side e f

theorem sweep_iff {step : Factory → Element → Code Unit Unit}
    {side ok : Element → Factory → Prop} {kinds : List Element} {fs : List Factory}
    (iff : ∀ e f, side e f ↔ ok e f)
    (runs : ∀ e f, side e f → Trace (step f e) () () ()) :
    Sweep step side kinds fs ↔ Roster ok kinds fs := by
  have loop : Roster ok kinds fs ↔ ∀ f ∈ fs, Visits (ok · f) kinds := by
    apply TypedTransferPlans.each .done _ fs
    intro x xs
    exact ⟨fun ok => by cases ok with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  rw [loop,Sweep,all_steps]
  constructor
  · rintro ⟨_,seen⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e n => (iff e f).mp (seen f m e n)
  · intro ok
    have seen := fun f m e n => (iff e f).mpr (TypedArrayFamily.visits_iff.mp (ok f m) e n)
    exact ⟨fun f m e n => runs e f (seen f m e n),seen⟩

def Targets (p : TypedSetContent.Program) (flags : Features) (half le : Bool)
    (e : Element) (f : Factory) :=
  ∃ h, Created .factory [p.value] e f le h ∧
    Sweep (fun g d => allocate (zero p.mode.target) le (p.mode.factory g) d)
      (fun d g => Row p e d f g le h) (p.mode.target.elements half) flags.factories

theorem nested_iff : (∀ le, Targets p flags half le e f) ↔ Nested p flags half e f := by
  have inner (le : Bool) (h : Bytes) :
      Sweep (fun g d => allocate (zero p.mode.target) le (p.mode.factory g) d)
        (fun d g => Row p e d f g le h) (p.mode.target.elements half) flags.factories ↔
      Roster (fun d g => Visit p e d f g le h) (p.mode.target.elements half) flags.factories := by
    apply sweep_iff (fun _ _ => row_iff)
    rintro _ _ ⟨_,_,create,_⟩
    exact allocated create
  constructor
  · intro all le
    obtain ⟨h,create,visit⟩ := all le
    exact ⟨h,created_iff.mp create,(inner le h).mp visit⟩
  · intro all le
    obtain ⟨h,create,visit⟩ := all le
    exact ⟨h,created_iff.mpr create,(inner le h).mpr visit⟩

def Schedule (p : TypedSetContent.Program) (flags : Features) (half : Bool) :=
  let kinds := p.mode.source.elements half
  let fs := factories .mutable flags
  ∀ le, Sweep (allocate p.value le) (Targets p flags half le) kinds fs

theorem schedule_iff : Schedule p flags half ↔
    Roster (Nested p flags half) (p.mode.source.elements half) (factories .mutable flags) := by
  have runs (le : Bool) (e f) (ok : Targets p flags half le e f) :
      Trace (allocate p.value le f e) () () () := by
    obtain ⟨_,create,_⟩ := ok
    exact allocated create
  have sweep := sweep_iff (step := allocate p.value true)
    (kinds := p.mode.source.elements half) (fs := factories .mutable flags)
    (fun _ _ => @nested_iff _ _ _ p flags)
    (fun e f ok => runs true e f (ok true))
  rw [← sweep]
  constructor
  · intro all
    exact ⟨(all true).1,fun f m e n le => (all le).2 f m e n⟩
  · rintro ⟨_,all⟩ le
    exact ⟨all_steps.mpr (fun f m e n => runs le e f (all f m e n le)),
      fun f m e n => all f m e n le⟩

def Checked (p : TypedSetContent.Program) :=
  ∀ flags : Features, Environment p flags → ∀ half, Schedule p flags half

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ok flags env half => schedule_iff.mp (ok flags env half),
    fun ok flags env half => schedule_iff.mpr (ok flags env half)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetContent.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetContent.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetContentComposition
