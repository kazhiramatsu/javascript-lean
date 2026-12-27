import Test262AssignmentCloseStep

/-!
Distinguish a throwing return getter from an invalid return method.
Both are superseded by the already constructed exception, whose actual
constructor is compared by assert.throws in the post-cleanup heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

def notCallable (h : World) : V → Bool
  | .primitive .undef | .primitive .null => false
  | .object fn => !ObjectBox.callable h fn
  | _ => true

def outcome : Cleanup → Objects.Completion V
  | .fail reason => .throwValue (.primitive (.text reason))
  | .invalid v => .normal v

def valid (h : World) : Cleanup → Bool
  | .fail _ => true
  | .invalid v => notCallable h v

def problem : Cleanup → Objects.Completion (Option V)
  | .fail reason => .throwValue (.primitive (.text reason))
  | .invalid _ => .typeError

variable {it : Iterator} {c : Cleanup} {h t : World} {err : ObjectId}

theorem invoke_failure (ok : valid h c = true) :
    Closing.invoke it.hooks it.id (outcome c,h) = (problem c,h) := by
  cases c with
  | fail => rfl
  | invalid v =>
    cases v with
    | primitive d =>
      cases d <;> first | rfl | cases ok
    | symbol => rfl
    | object fn =>
      change (!ObjectBox.callable h fn) = true at ok
      change (if ObjectBox.callable h fn then _ else _) = _
      split
      · rename_i yes
        rw [yes] at ok; cases ok
      · rfl

def cleanup (it : Iterator) (c : Cleanup) (h : World) : Option World := do
  let (got,t) ← Objects.get it.call h it.id Closing.returnKey (.object it.id) h.nodes.length
  guard (decide (got = outcome c))
  guard (valid t c)
  return t

def Failed (it : Iterator) (c : Cleanup) (h t : World) : Prop :=
  Get it.call h it.id Closing.returnKey (.object it.id) h.nodes.length (outcome c,t) ∧
    valid t c = true

theorem cleanup_iff : cleanup it c h = some t ↔ Failed it c h t := by
  unfold cleanup
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    obtain ⟨_,valid_,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded eq)] at read
    exact ⟨get_iff.mpr read,guarded valid_⟩
  · rintro ⟨read,valid_⟩
    refine repack (get_iff.mp read) (repack (require_eq rfl) ?_)
    rw [valid_]
    rfl

theorem Failed.kept (failure : Failed it c h t) (error : ObjectId) :
    Closing.invoke it.hooks it.id (outcome c,t) = (problem c,t) ∧
    Closing.close (A := Unit) it.hooks h it.id (.throwValue (.object error)) =
      some (.throwValue (.object error),t) := by
  have inv := invoke_failure (it := it) failure.2
  exact ⟨inv,Closing.close_iff.mpr ⟨_,failure.1,by rw [inv];rfl⟩⟩

-- The existing binding interpreter abstracts exceptions to constructor
-- tags. This is a projection for any such abstraction of thrown values.
def abstractResult {A : Type} (tag : V → Destructuring.Error) :
    Objects.Completion A → Except Destructuring.Error A
  | .normal a => .ok a
  | .typeError => .error .typeError
  | .throwValue v => .error (tag v)

def validResult : Option V → Bool
  | none | some (.object _) => true
  | _ => false

theorem Failed.binding_projection (failure : Failed it c h t) (error : ObjectId)
    (tag : V → Destructuring.Error) :
    (Closing.close (A := Unit) it.hooks h it.id (.throwValue (.object error))).map
      (fun out => (abstractResult tag out.1,out.2)) =
    some (Destructuring.closeResult (.error (tag (.object error)))
      (abstractResult tag ((problem c).map validResult)),t) := by
  rw [(failure.kept error).2]
  rfl

def trial (strict : Bool) (f : Frame) (h : World) (c : Cleanup) : Option World := do
  let (it,s) := install h c
  let t ← acquire it s
  guard (reference f t)
  let u ← advance it t
  let (.throwValue (.object err),w) ← fault f strict u | none
  let final ← cleanup it c w
  let ctor ← ObjectBox.read final err (key "constructor")
  guard (decide (ctor = .object f.constructorId))
  return final

def Trial (strict : Bool) (f : Frame) (h : World) (c : Cleanup) (last : World) : Prop :=
  ∃ it s t u err w, install h c = (it,s) ∧ Acquired it s t ∧ reference f t = true ∧
    Opened it t u ∧ Fault f strict u err w ∧ Failed it c w last ∧
    Closing.Closed (A := Unit) it.hooks w it.id (.throwValue (.object err))
      (.throwValue (.object err),last) ∧
    ObjectBox.read last err (key "constructor") = some (.object f.constructorId)

variable {strict : Bool} {f : Frame} {last : World}

theorem trial_iff : trial strict f h c = some last ↔ Trial strict f h c last := by
  unfold trial
  constructor
  · intro ok
    cases installed : install h c with
    | mk it s =>
      rw [installed] at ok
      obtain ⟨t,got,ok⟩ := unpack ok
      obtain ⟨_,ref,ok⟩ := unpack ok
      obtain ⟨u,next,ok⟩ := unpack ok
      obtain ⟨⟨status,w⟩,faulted,ok⟩ := unpack ok
      cases status <;> try cases ok
      rename_i err
      cases err <;> try cases ok
      rename_i id
      obtain ⟨z,bad,ok⟩ := unpack ok
      obtain ⟨ctor,read,ok⟩ := unpack ok
      obtain ⟨_,valid_,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded valid_)] at read
      have failed := cleanup_iff.mp bad
      exact ⟨_,_,_,_,_,_,installed,acquire_iff.mp got,guarded ref,advance_iff.mp next,
        fault_iff.mp faulted,failed,Closing.close_iff.mp (failed.kept id).2,read⟩
  · rintro ⟨_,_,_,_,_,_,installed,got,ref,next,faulted,bad,_,read⟩
    rw [installed]
    refine repack (acquire_iff.mpr got) ?_
    rw [ref]
    exact repack (x := ()) rfl (repack (advance_iff.mpr next)
      (repack (fault_iff.mpr faulted) (repack (cleanup_iff.mpr bad)
        (repack read (repack (require_eq rfl) rfl)))))
end JsProof.Test262.AssignmentClose
