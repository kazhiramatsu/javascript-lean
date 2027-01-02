import FlowClassStringRawMethod

/-! Bindings retain the current heap. Saved results are read from the updated environment, and caught exceptions leave the next command at the final conversion state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRaw.RawFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open StringCodes.CodesFlow (inputs_iff reference reference_iff inspect inspect_iff)
open PrimitiveHome (key)
open Values (Text)

open StringCalls (remember)

def store (name : String) (v : V) : Code Unit :=
  .read fun h => .write (remember name v h) (.done ())

theorem store_iff {name v h u} :
    Runs machine (store name v) h () u ↔ u = remember name v h := by
  rw [Flow.Linear.runs_iff]
  exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

def saved (name : String) (want : Text) : Objects.Completion Text → Code Unit
  | .normal s => (store name (.primitive (.text s))).bind fun _ => .read fun h =>
      expectTrue (decide (h.extra.read name = some (.primitive (.text want))))
  | _ => .blocked "String.raw did not return normally"

theorem saved_iff {name want out h t} :
    Runs machine (saved name want out) h () t ↔
      out = .normal want ∧ t = remember name (.primitive (.text want)) h ∧
      t.extra.read name = some (.primitive (.text want)) := by
  constructor
  · intro ran
    cases out with
    | normal s =>
      obtain ⟨_,u,wrote,check⟩ := Runs.bind_iff.mp ran
      obtain rfl := store_iff.mp wrote
      rw [Runs.read_iff] at check
      obtain ⟨eq,last⟩ := (Confirms.test ..).run.mp check
      have same := of_decide_eq_true eq
      rw [remembered] at same
      cases same
      exact ⟨rfl,last,last ▸ remembered ..⟩
    | _ => cases ran
  rintro ⟨rfl,rfl,read⟩
  exact Runs.bind_iff.mpr ⟨_,_,store_iff.mpr rfl,
    Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true read,rfl⟩)⟩

def command : Statement → Code Unit
  | .bind name x => (evaluate x).bind (store name)
  | .check c want => (call c).bind fun reply => inspect (result reply) want
  | .save name c want => (call c).bind (saved name want)

theorem command_iff {h x t} : Runs machine (command x) h () t ↔ Step h x t := by
  constructor
  · intro run
    cases x with
    | bind name x =>
      obtain ⟨_,_,ok,stored⟩ := Runs.bind_iff.mp run
      rw [store_iff.mp stored]
      exact .bind (evaluate_iff.mp ok)
    | check c want =>
      obtain ⟨_,_,ok,checked⟩ := Runs.bind_iff.mp run
      obtain ⟨seen,rfl⟩ := inspect_iff.mp checked
      exact .check ⟨_,call_iff.mp ok,seen⟩
    | save name c want =>
      obtain ⟨_,_,ok,checked⟩ := Runs.bind_iff.mp run
      obtain ⟨rfl,rfl,read⟩ := saved_iff.mp checked
      exact .save (call_iff.mp ok) read
  intro one
  cases one with
  | bind value => exact Runs.bind_iff.mpr ⟨_,_,evaluate_iff.mpr value,store_iff.mpr rfl⟩
  | check observed =>
    obtain ⟨_,called,seen⟩ := observed
    exact Runs.bind_iff.mpr ⟨_,_,call_iff.mpr called,inspect_iff.mpr ⟨seen,rfl⟩⟩
  | save hit read =>
    exact Runs.bind_iff.mpr ⟨_,_,call_iff.mpr hit,saved_iff.mpr ⟨rfl,rfl,read⟩⟩

theorem program_iff {h xs t} : Runs machine (Flow.Series.compile command xs) h () t ↔
    Ran h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .more (command_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | more one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringRaw.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringRaw.RawFlow
