import FlowSeries
import JModelArrayLengthEffects
import Test262ArrayConfigGuard

/-!
Every attempted reconfiguration allocates one descriptor object. The
expected exception must preserve that post-allocation heap, which then
becomes the input to the next attempt. The exact list of appended
objects includes a separate entry for every repeated request.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ConfigGuard
open Test262 Test262.ArrayConfigGuard
open ArrayLengthRestore (Memory ops items)
open ArrayLengthVM
open Flow.Linear (Code machine)
open Flow (Runs)
abbrev Input := Option Nat × Bool
variable {h t z : Memory} {r : Input} {rs : List Input} {p : ArrayConfigGuard.Program}

def confirm (fresh : Memory) (answer : Objects.Completion Objects.Value) : Code Memory Unit :=
  .read fun live => if answer = .typeError ∧ live = fresh then .done ()
    else .blocked "unexpected definition result or effects"

theorem confirmed {reply} :
    Runs machine (confirm h reply) t () z ↔ reply = .typeError ∧ t = h ∧ t = z := by
  rw [confirm,Runs.read_iff]
  by_cases ok : reply = .typeError ∧ t = h
  · rw [ite_eq_left ok,Runs.done_iff]
    exact ⟨fun ran => ⟨ok.1,ok.2,ran.2⟩,fun same => ⟨rfl,same.2.2⟩⟩
  · rw [ite_eq_right ok]
    exact ⟨fun bad => (nomatch bad),fun same => False.elim (ok ⟨same.1,same.2.1⟩)⟩

def attempt (r : Input) : Code Memory Unit :=
  .read fun h =>
    let pair := h.allocate (shape r).desc
    .write pair.2 ((invoke ops 2 (.define .object (.object pair.1))).bind (confirm pair.2))

theorem attempt_iff :
    Runs machine (attempt r) h () t ↔
      ∃ j, h.allocate (shape r).desc = (j,t) ∧
        Run (invoke ops 2 (.define .object (.object j))) t (.typeError,t) := by
  rw [attempt,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨answer,u,one,check⟩
    obtain ⟨rfl,same,rfl⟩ := confirmed.mp check
    exact ⟨_,by rw [same],Flow.VM.execution_iff.mpr (by rw [same] at one ⊢; exact one)⟩
  · rintro ⟨j,eq,ran⟩
    rw [eq]
    exact ⟨_,_,Flow.VM.execution_iff.mp ran,confirmed.mpr ⟨rfl,rfl,rfl⟩⟩

def Trials (h : Memory) (rs : List Input) (z : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile attempt rs) h)
    (Flow.VM.start (.done ()) z)

theorem trials_iff : Trials h rs z ↔ Tried h rs z := by
  rw [Trials,Flow.VM.execution_iff]
  induction rs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .nil,fun ok => by cases ok; rfl⟩
  | cons r rs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨t,one,rest⟩
      obtain ⟨j,allocated,ran⟩ := attempt_iff.mp one
      have fresh := h.allocate_fresh (shape r).desc
      have node := h.node_allocate (shape r).desc
      rw [allocated] at fresh node
      refine .more allocated fresh node ?_ (invoked_iff.mp ran) (ih.mp rest)
      intro i old hit
      have keep := Objects.Heap.allocate_preserves hit (shape r).desc
      rw [allocated] at keep
      exact keep
    · intro ok
      cases ok with
      | more alloc _ _ _ run rest =>
        exact ⟨_,attempt_iff.mpr ⟨_,alloc,invoked_iff.mpr run⟩,ih.mpr rest⟩

theorem split {left right} :
    Trials h (left ++ right) z ↔ ∃ t, Trials h left t ∧ Trials t right z := by
  rw [Trials,Flow.VM.execution_iff,Flow.Series.append]
  exact exists_congr fun _ => and_congr Flow.VM.execution_iff.symm Flow.VM.execution_iff.symm

theorem inventory (ran : Trials h rs z) :
    z.nodes = h.nodes ++ rs.map (fun x => (shape x).desc) := by
  induction rs generalizing h with
  | nil =>
    cases trials_iff.mp ran
    exact (List.append_nil _).symm
  | cons r rs ih =>
    obtain ⟨t,one,rest⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp ran)
    obtain ⟨_,made,_⟩ := attempt_iff.mp one
    have added : t.nodes = h.nodes ++ [(shape r).desc] := congrArg (fun pair => pair.2.nodes) made.symm
    rw [ih (Flow.VM.execution_iff.mpr rest),added,List.append_assoc,List.map_cons,List.singleton_append]

def Seen (p : ArrayConfigGuard.Program) :=
  ∃ o z, Objects.Arrays.literal (some 1) (items p.ns) = some o ∧
    Trials (initial o) p.requests z ∧
    z.nodes = (initial o).nodes ++ p.requests.map (fun x => (shape x).desc)

theorem seen_iff : Seen p ↔ ArrayConfigGuard.Verified p := by
  constructor
  · rintro ⟨o,z,built,ran,_⟩
    have all := trials_iff.mp ran
    exact ⟨o,z,built,(Objects.Arrays.literal_length built).1,all,
      all.preserves rfl,fun _ _ hit => all.preserves hit⟩
  · rintro ⟨o,z,built,_,all,_⟩
    exact ⟨o,z,built,trials_iff.mpr all,inventory (trials_iff.mpr all)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArrayConfigGuard.Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.ConfigGuard
