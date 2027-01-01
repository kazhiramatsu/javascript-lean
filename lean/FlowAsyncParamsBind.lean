import FlowAsyncParamsInputs

/-! Each initializer first chooses between the supplied argument and
    its default. Record any side effect before writing the new binding.
    A failing attempt is the last one in the history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Attempt)

def compute (g : Globals) (names : List String) (p : Param) (v : Option Async.Value) :
    Code Attempt :=
  .read fun _ =>
    match AsyncParams.choose p v with
    | none => .done ⟨p.name,v,none,.ok (AsyncParams.supplied v)⟩
    | some init => .read fun s =>
        .done ⟨p.name,v,some init,AsyncParams.runDefault g names s.scope init⟩

variable {g : Globals} {names : List String} {ps : List Param} {p : Param}
  {v : Option Async.Value} {vs : List Async.Value} {s t : Frame}

theorem compute_iff {a : Attempt} :
    Runs machine (compute g names p v) s a t ↔
      AsyncParams.attempt g names s.scope p v = a ∧ s = t := by
  rw [compute,Runs.read_iff,AsyncParams.attempt,AsyncParams.computed]
  cases AsyncParams.choose p v with
  | none => exact Runs.done_iff
  | some => exact Runs.read_iff.trans Runs.done_iff

def write (w : World) (k : Code Binding) : Code Binding :=
  .read fun f => .write {f with scope := w} k

def initializeOne (a : Attempt) (k : Code Binding) : Code Binding :=
  .read fun f =>
    let updated := f.scope.after a
    write updated <|
      match a.answer with
      | .error e => .done ⟨updated,some e,[a]⟩
      | .ok v => write (updated.bind a.name v) <|
          k.bind fun later => .done (later.prepend a)

def initializeList (g : Globals) (names : List String) :
    List Param → List Async.Value → Code Binding
  | [],_ => .read fun f => .done ⟨f.scope,none,[]⟩
  | p::ps,vs => (compute g names p vs.head?).bind fun a =>
      initializeOne a (initializeList g names ps vs.tail)

theorem initialized {b : Binding} :
    Runs machine (initializeList g names ps vs) s b t ↔
      AsyncParams.instantiate g names s.scope ps vs = b ∧ t = {s with scope := b.world} := by
  induction ps generalizing vs b s t with
  | nil =>
    rw [initializeList,Runs.read_iff,Runs.done_iff,AsyncParams.instantiate]
    constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [initializeList,Runs.bind_iff]
    constructor
    · rintro ⟨a,u,computeOne,run⟩
      obtain ⟨rfl,rfl⟩ := compute_iff.mp computeOne
      rw [initializeOne,Runs.read_iff,write,Runs.read_iff,Runs.write_iff] at run
      rw [AsyncParams.instantiate]
      dsimp only at run ⊢
      cases answer : (AsyncParams.attempt g names s.scope p vs.head?).answer with
      | error =>
        rw [answer] at run
        cases run
        exact ⟨rfl,rfl⟩
      | ok =>
        rw [answer] at run
        obtain ⟨later,next,tail,done⟩ := Runs.bind_iff.mp
          (Runs.write_iff.mp (Runs.read_iff.mp run))
        obtain ⟨ok,rfl⟩ := ih.mp tail
        cases done
        cases ok
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      refine ⟨_,s,compute_iff.mpr ⟨rfl,rfl⟩,?_⟩
      rw [initializeOne,Runs.read_iff,write,Runs.read_iff,Runs.write_iff,AsyncParams.instantiate]
      dsimp only
      cases (AsyncParams.attempt g names s.scope p vs.head?).answer with
      | error => exact .done
      | ok =>
        exact .read (.write (Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨rfl,rfl⟩,.done⟩))

theorem binding_iff {b : Binding} :
    Runs machine (initializeList g names ps vs) s b t ↔
      AsyncParams.Instantiates g names s.scope ps vs b ∧ t = {s with scope := b.world} :=
  initialized.trans (and_congr AsyncParams.instantiates.symm Iff.rfl)

end JsProof.Test262.AsyncParamsComposition
