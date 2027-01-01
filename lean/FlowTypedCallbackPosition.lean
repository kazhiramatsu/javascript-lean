import FlowCallbackBoundary
import ObjectTypedCallback

/-! A typed receiver performs Get at the directed element index without
checking for holes. The slot and its planned invocation are logged before
control enters the shared array callback algorithm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Typed
open Profile (Store)
open Objects.ArrayCallback (Event Progress Control Trail Transition nextStep)
open Objects.TypedArrays.Callback (Traversal)
open Observation (exit record)
variable {S F : Type}

abbrev Read (S : Type) := Store S → Nat → Option Val
abbrev Method (S : Type) := Objects.TypedArrays.Callback.Plan S

structure Supports (body : Entry.Body S F) (fn : F) (read : Read S) (q : Method S) : Prop where
  receiver : ∀ h i, i < q.length → read h i = q.hooks.get h i
  function : Entry.Implements body fn q.loop.ops

def applyValue (fn : F) (q : Method S) (p : Progress) (i : Nat) (v : Val) :
    Entry.Code S F (Objects.Completion Control) :=
  let ops := Profile.hooks q.loop.ops
  (Entry.inside fn (Algorithm.present ops.create ops.invoke (view q.loop) p i v)).bind fun answer =>
    match record answer with
    | some x => .done x
    | none => .blocked "unrepresentable callback transition"

def position (fn : F) (read : Read S) (q : Method S) (p : Progress) (pos : Nat) :
    Entry.Code S F (Objects.Completion Control) :=
  .read fun s =>
    let i := q.index pos
    match read s.heap i with
    | none => .blocked "typed read"
    | some v =>
      .write {s with log := q.event p i v :: s.log} (applyValue fn q p i v)

variable {body : Entry.Body S F} {fn : F} {q : Method S} {read : Read S}
  {p : Progress} {h : Store S} {t : Profile.State S} {pos i : Nat} {v : Val}
  {log : List Event} {result : Objects.Completion Control}

theorem applyValue_iff (ok : Entry.Implements body fn q.loop.ops) :
    Runs (Entry.machine body) (applyValue fn q p i v) ⟨h,log⟩ result t ↔
      ∃ u, q.loop.present h p i v = some (result,u) ∧ t = ⟨u,log⟩ := by
  rw [applyValue,Runs.bind_iff]
  constructor
  · rintro ⟨reply,u,before,after⟩
    obtain ⟨⟨status,z⟩,ran,eq⟩ := (Profile.present q.loop h p i v log).runs_iff.mp
      ((Entry.runs_iff ok).mp before)
    change (exit id status,⟨z,log⟩) = (reply,u) at eq
    cases eq
    rw [Observation.record_exit] at after
    cases after
    exact ⟨z,ran,rfl⟩
  · rintro ⟨u,ran,rfl⟩
    refine ⟨exit id result,⟨u,log⟩,(Entry.runs_iff ok).mpr ?_,?_⟩
    · exact (Profile.present q.loop h p i v log).forward _ ran
    · rw [Observation.record_exit]; exact .done

theorem position_iff (ok : Supports body fn read q) (inside : pos < q.length) :
    Runs (Entry.machine body) (position fn read q p pos) ⟨h,log⟩ result t ↔
      ∃ v u, q.hooks.get h (q.index pos) = some v ∧
        q.loop.present h p (q.index pos) v = some (result,u) ∧
        t = ⟨u,q.event p (q.index pos) v :: log⟩ := by
  rw [position,Runs.read_iff]
  dsimp only
  rw [ok.receiver _ _ (Objects.TypedArrays.Callback.in_bounds inside)]
  cases q.hooks.get h (q.index pos) with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨_,_,no,_⟩; cases no
  | some x =>
    rw [Runs.write_iff,applyValue_iff ok.function]
    constructor
    · rintro ⟨u,ran,eq⟩; exact ⟨x,u,rfl,ran,eq⟩
    · rintro ⟨v,u,same,ran,eq⟩; cases same; exact ⟨u,ran,eq⟩

end JsProof.Flow.Callback.Typed
