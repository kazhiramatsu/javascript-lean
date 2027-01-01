import FlowDynamicOptionBoundary
import FlowModuleLiveLoader
import Test262DynamicOptionRequest

/-!
Tie the exact request trace to the supplied path and module type.
The optional second call dispatches separately. Both use a single live
module execution, including a fresh default binding for JSON data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.DynamicOptionComposition.Load
open DynamicOption.Load
open Flow.Linear (Code effect fetch insist machine expansion)

open DynamicOption (Call Log ascii)
open Modules (File Format)

abbrev Client := DynamicOption.Load.Program

def first (p : Client) : Code DynamicOption.Interrupt.Store Call :=
  .read fun s => fetch (pause s p.form) fun suspended =>
    .read fun _ => fetch (suspended.resume .undef) fun opts => .done ⟨.text p.path,opts⟩

theorem first_eq (p : Client) :
    effect (first p) {} = p.first.map (fun c => (c,{})) := by
  rw [first,effect,DynamicOption.Load.Program.first]
  rcases pause {} p.form with _|s
  · rfl
  · dsimp only [fetch,Bind.bind,Option.bind]
    rw [effect]
    cases s.resume .undef <;> rfl

def More (name : Values.Text) (kind : Format) : Form → Prop
  | .both other _ => Trace (second other) (.request name (expected kind),[])
  | _ => True

structure Launched (dep : File) (kind : Format) (p : Client) : Prop where
  start : ∃ c, Flow.Runs machine (first p) {} c {} ∧
    Trace c (.request (ascii dep.name) (expected kind),p.form.log)
  other : More (ascii dep.name) kind p.form
  immediate : p.form.sync p.form.log = true

variable {dep : File} {kind : Format} {p : Client} {m : Namespace}

theorem issued_iff {c : Call} {name : Values.Text} {attrs : Attributes} {log : Log} :
    Trace c (.request name attrs,log) ↔ Issued c name attrs log :=
  ⟨fun h => ⟨trace_iff.mp h,fun _ => (continue_eq _ _ _).symm.trans
      (Flow.Linear.runs_iff.mp (requested h))⟩,
   fun h => trace_iff.mpr h.operation⟩

theorem more_iff (name : Values.Text) (kind : Format) (f : Form) :
    More name kind f ↔ f.More name kind := by
  cases f <;> first | exact Iff.rfl | exact issued_iff

theorem launched_iff : Launched dep kind p ↔ DynamicOption.Load.Launched dep kind p := by
  constructor
  · rintro ⟨⟨c,run,got⟩,other,sync⟩
    rw [Flow.Linear.runs_iff,first_eq] at run
    obtain ⟨a,h,eq⟩ := Objects.Assign.map_some run
    cases eq
    exact ⟨⟨_,h,issued_iff.mp got⟩,(more_iff _ _ _).mp other,sync⟩
  · rintro ⟨⟨c,h,got⟩,other,sync⟩
    exact ⟨⟨c,Flow.Linear.runs_iff.mpr (by rw [first_eq,h]; rfl),issued_iff.mpr got⟩,
      (more_iff _ _ _).mpr other,sync⟩

def instantiate (dep : File) (m : Namespace) : ModuleLiveComposition.Code Unit :=
  (ModuleLiveComposition.instantiate (m.db dep) [m.src dep]).bind fun _ =>
    ModuleLiveComposition.compile (m.db dep) [m.src dep]

structure Loaded (dep : File) (m : Namespace) : Prop where
  name : format dep = some m.format
  raw : number dep.source m.format = some m.number
  link : Modules.Links (m.db dep) dep.name .ready
  noThen : ModuleLive.lookup (m.db dep) dep.name "then" = some .absent
  executed : Flow.VM.Trace expansion (Flow.VM.start (instantiate dep m) [])
    (Flow.VM.start (.done ()) m.env)
  value : Flow.Runs machine (ModuleLiveComposition.exported (m.db dep) dep.name "default")
    m.env (.value (.scalar (.number m.number))) m.env

theorem loaded_iff : Loaded dep m ↔ DynamicOption.Load.Loaded dep m := by
  constructor
  · rintro ⟨name,raw,link,noThen,run,value⟩
    rw [Flow.VM.execution_iff,instantiate,Flow.Runs.bind_iff] at run
    obtain ⟨⟨⟩,s,setup,trace⟩ := run
    rw [Flow.Linear.runs_iff,ModuleLiveComposition.exported_eq] at value
    obtain ⟨v,found,same⟩ := Objects.Assign.map_some value
    cases same
    exact ⟨name,raw,link,noThen,⟨s,
      ModuleLiveComposition.instantiate_iff.mp (Flow.VM.execution_iff.mpr setup),
      ModuleLiveComposition.trace_iff.mp (Flow.VM.execution_iff.mpr trace)⟩,found⟩
  · rintro ⟨name,raw,link,noThen,⟨s,setup,trace⟩,value⟩
    refine ⟨name,raw,link,noThen,Flow.VM.execution_iff.mpr ?_,?_⟩
    · exact Flow.Runs.bind_iff.mpr ⟨(),s,
        Flow.VM.execution_iff.mp (ModuleLiveComposition.instantiate_iff.mpr setup),
        Flow.VM.execution_iff.mp (ModuleLiveComposition.trace_iff.mpr trace)⟩
    · rw [Flow.Linear.runs_iff,ModuleLiveComposition.exported_eq,value]
      rfl

end JsProof.Test262.DynamicOptionComposition.Load
