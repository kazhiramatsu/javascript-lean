import FlowClassStringRawUpdate

/-! Array assignment computes the reference before the right hand side. Every subsequent static call resolves the built-in again on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawAssign.AssignFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V get get_effect)
open StringRaw.RawFlow (call call_iff create create_iff store store_iff resolve resolve_iff)
open Objects.StringRaw (rawKey)
open Values (Text Datum)

open JsProof.Test262.StringRaw (initial remembered)

def location (name : String) : Code ObjectId :=
  .read fun h => match h.extra.read name with
  | some (.object i) => .done i
  | _ => .blocked "expected an object binding"

theorem location_iff {name h i t} : Flow.Runs machine (location name) h i t ↔
    h.extra.read name = some (.object i) ∧ t = h := by
  rw [location,Flow.Linear.runs_iff,effect]
  constructor
  · intro ran
    rcases seen : h.extra.read name with _|(_|j|_) <;> rw [seen] at ran <;> cases ran
    exact ⟨rfl,rfl⟩
  rintro ⟨eq,rfl⟩
  rw [eq];rfl

def command : Action → Code Unit
  | .start x => (create (.array [])).bind (store x)
  | .update x b =>
    (location x).bind fun i => (create b).bind (changeRaw i)
  | .expect c w => StringRaw.RawFlow.command (.check c w)
  | .arity d => resolve.bind fun _ =>
    (get 40 Assign.lengthKey).bind fun out =>
      expectTrue (decide (out = .normal (.primitive d)))

theorem command_iff {a h t} : Flow.Runs machine (command a) h () t ↔ Step h a t := by
  constructor
  · intro ran
    cases a with
    | start name =>
      obtain ⟨_,_,made,stored⟩ := Flow.Runs.bind_iff.mp ran
      rw [store_iff.mp stored]
      exact .start (create_iff.mp made) (remembered ..)
    | update name b =>
      obtain ⟨i,_,read,rest⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨found,rfl⟩ := location_iff.mp read
      obtain ⟨_,_,made,wrote⟩ := Flow.Runs.bind_iff.mp rest
      exact .update found (create_iff.mp made) (change_iff.mp wrote)
    | expect c w =>
      cases (StringRaw.RawFlow.command_iff (x := .check c w)).mp ran with
      | check result => exact .expect result
    | arity d =>
      obtain ⟨_,u,read,rest⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨v,_,get,check⟩ := Flow.Linear.joined.mp rest
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
      cases of_decide_eq_true eq
      rw [get_effect] at get
      exact .arity (resolve_iff.mp read) (StringScripts.lookup_iff.mp get)
  intro actual
  cases actual with
  | start made _ => exact Flow.Runs.bind_iff.mpr ⟨_,_,create_iff.mpr made,store_iff.mpr rfl⟩
  | update read made wrote =>
    exact Flow.Runs.bind_iff.mpr ⟨_,_,location_iff.mpr ⟨read,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨_,_,create_iff.mpr made,change_iff.mpr wrote⟩⟩
  | expect result => exact StringRaw.RawFlow.command_iff.mpr (.check result)
  | arity method lookup =>
    exact Flow.Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr method,Flow.Linear.joined.mpr
      ⟨_,_,(get_effect ..).trans (StringScripts.lookup_iff.mpr lookup),
        (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

theorem program_iff {h xs t} : Flow.Runs machine (Flow.Series.compile command xs) h () t ↔
    Runs h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (command_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringRawAssign.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringRawAssign.AssignFlow
