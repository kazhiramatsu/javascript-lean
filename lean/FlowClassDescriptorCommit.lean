import FlowClassDescriptorCollect
import ObjectDefineProperties

/-! The second phase starts only after the whole collection succeeded.
    Rejection in commit returns the heap after the completed prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DescriptorEffect
open Objects (Heap Key ObjectId Descriptor Found)
open Objects.Properties (Field Fields Hooks Entries)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {hooks : Hooks S} {fire : Dispatcher S Q R}

def commit (id : ObjectId) : Entries → Code S Q R Objects.Value
  | [] => .done (.normal (.object id))
  | (k,d)::rest => next (apply .object id k d) (fun _ => commit id rest)

theorem commit_iff (id ds) :
    Implements sys (commit id ds) (fun h => Objects.Properties.commit h id ds) := by
  induction ds with
  | nil => exact Implements.done _
  | cons pair rest ih =>
    intro h out t
    rcases pair with ⟨k,d⟩
    rw [commit,chain (apply_iff .object id k d) (fun _ => ih)]
    dsimp only [Objects.Properties.commit,Objects.Compound.chain,Objects.Properties.applyOne]
    cases h.node id with
    | none => rfl
    | some o =>
      dsimp only
      cases Objects.Properties.define o k d <;> rfl

def defineMany (hooks : Hooks S) (fire : Dispatcher S Q R)
    (fuel id src : Nat) : Code S Q R Objects.Value :=
  .read fun h =>
  match h.node src with
  | none => .blocked "missing properties argument"
  | some o => next (collect hooks fire fuel src o.ownKeys) (commit id)

theorem many_iff (ok : Dispatches sys fire hooks.call) (fuel id src) :
    Implements sys (defineMany hooks fire fuel id src)
      (fun h => Objects.Properties.defineProperties hooks h fuel id src) := by
  intro h out t
  rw [defineMany,Runs.read_iff]
  dsimp only [Objects.Properties.defineProperties]
  cases h.node src with
  | none => exact Implements.blocked _
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [chain (collect_iff ok fuel src o.ownKeys) (commit_iff id)]
    dsimp only [Objects.Compound.chain]
    cases Objects.Properties.collect hooks fuel h src o.ownKeys with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem defined_many {e : Expansion (Heap S) Q R} (ok : Dispatches (plain e) fire hooks.call)
    {fuel id src h out t} :
    VM.Trace e (VM.start (defineMany hooks fire fuel id src) h)
      (VM.start (.done out) t) ↔ Objects.Properties.DefinesMany hooks h fuel id src (out,t) :=
  VM.execution_iff.trans ((many_iff ok fuel id src).trans Objects.Properties.defineProperties_iff)

theorem partial_write (id k d rest) {h : Heap S} {o updated out t}
    (node : h.node id = some o) (yes : Objects.Properties.define o k d = some updated) :
    Runs sys (commit id ((k,d) :: rest)) h out t ↔
      Runs sys (commit id rest) (h.setNode id updated) out t := by
  rw [commit_iff,commit_iff]
  dsimp only [Objects.Properties.commit]
  rw [node]
  dsimp only
  rw [yes]

end JsProof.Flow.DescriptorEffect
