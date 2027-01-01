import FlowClassOrderFrame
import FlowClassPrivateWitness
import Test262ComputedReservedRun

/-! A computed constructor key can replace an ordinary prototype method.
    A rejected descriptor retains the allocation of the offending method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedReserved.ReservedFlow
open Values Objects Classes.ClassFlow
open Objects.Properties (define define_iff rejected_iff)
open Classes (Store)
open ComputedOrder (Frame)
open ComputedOrder.OrderFlow (unpack repack)
open Flow (Runs)

variable {h t : Store} {f : Frame}

def start (name : String) : ProgramStep Frame :=
  (ComputedOrder.OrderFlow.begin .instance).bind fun f =>
  commit (fun h => Classes.define h f.ctor "name"
    (.data (.primitive (.text ((bytes name).map Char.toNat))) false false true)) f

theorem start_iff {name} :
    Runs machine (start name) Classes.empty f h ↔ ComputedReserved.start name = some (f,h) := by
  rw [start,Runs.bind_iff,ComputedReserved.start]
  constructor
  · rintro ⟨_,_,init,last⟩
    exact repack (ComputedOrder.OrderFlow.begin_iff.mp init) ((commit_iff ..).mp last)
  · intro ok
    obtain ⟨⟨_,_⟩,init,last⟩ := unpack ok
    exact ⟨_,_,ComputedOrder.OrderFlow.begin_iff.mpr init,(commit_iff ..).mpr last⟩

inductive Exit where
  | normal
  | denied

def Exit.report : Exit → Store → Completion
  | .normal,h => .normal h
  | .denied,h => .typeError h

def install (f : Frame) (d : Definition) : ProgramStep Exit :=
  (.action (fun h => some (d.kind.allocate f h)) "allocate class member" :
      ProgramStep ObjectId).bind fun id =>
  fetch (fun h => h.node (d.target f)) fun o =>
  match define o d.name.key (d.kind.fields id) with
  | none => .done .denied
  | some next =>
    .read fun h => .write (h.setNode (d.target f) next) (.done .normal)

def members (f : Frame) : List Definition → ProgramStep Exit
  | [] => .done .normal
  | d::ds => (install f d).bind fun
    | .normal => members f ds
    | .denied => .done .denied

theorem members_iff {ds out} :
    Runs machine (members f ds) h out t ↔ Evaluation f h ds (out.report t) := by
  induction ds generalizing h with
  | nil =>
    cases out <;> constructor
    all_goals intro step; cases step
    · exact .done
    · exact .done
  | cons d ds ih =>
    rw [← run_iff,members,install,Runs.bind_iff,run]
    obtain ⟨id,u,alloc⟩ : ∃ id u, d.kind.allocate f h = (id,u) := ⟨_,_,rfl⟩
    rw [alloc]
    constructor
    · rintro ⟨result,_,made,last⟩
      obtain ⟨_,_,initial,more⟩ := Runs.bind_iff.mp made
      rw [Runs.action_iff,Option.some.injEq,alloc] at initial
      cases initial
      obtain ⟨obj,found,more⟩ := fetch_iff.mp more
      refine repack found ?_
      cases eq : define obj d.name.key (d.kind.fields id) with
      | none =>
        rw [eq] at more
        cases more
        cases last
        rfl
      | some next =>
        rw [eq,Runs.read_iff,Runs.write_iff] at more
        cases more
        exact (ih.mp last).replay
    · intro ok
      obtain ⟨obj,found,more⟩ := unpack ok
      cases eq : define obj d.name.key (d.kind.fields id) with
      | none =>
        rw [eq] at more
        cases out <;> cases more
        exact ⟨.denied,_,Runs.bind_iff.mpr
          ⟨_,_,Runs.action_iff.mpr (congrArg some alloc),fetch_iff.mpr
            ⟨_,found,by rw [eq];exact .done⟩⟩,.done⟩
      | some next =>
        rw [eq] at more
        exact ⟨.normal,_,Runs.bind_iff.mpr
          ⟨_,_,Runs.action_iff.mpr (congrArg some alloc),fetch_iff.mpr
            ⟨_,found,by rw [eq];exact .read (.write .done)⟩⟩,ih.mpr (run_iff.mp more)⟩

end JsProof.Test262.ComputedReserved.ReservedFlow
