import Test262AsyncHead
import Test262AsyncEdgeComplete
import Test262PromiseSpecTheorems

/-!
Reaction rules for for-await-of over a synchronous list, through the
comparison and both possible exit callbacks. Inputs can have arbitrary length.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncHead
open Async (Outcome unitResult)

open AsyncEdge (value)

abbrev Commands := List (AsyncEdge.Op Tag)

/-- At each pull the adapter owns one capability and the synchronous
value gets its own PromiseResolve operation. -/
def Request (id : Nat) (item : Option Nat) : Commands :=
  [.alloc,.alloc,.settle (id+1) (.fulfilled (value item)),
    .on (id+1) (.unwrap id item),.on id (.resume id item)]

inductive Reaction (p : Program) (fresh : Nat) (s : Cursor) : Job → Cursor → Commands → Prop
  | unwrap {id item} :
      s.phase = .wrapping id → item = s.todo.head? →
      Reaction p fresh s (.unwrap id item,.fulfilled (value item))
        {s with phase := .resuming id} [.settle id (.fulfilled (.object id))]
  | done {id} :
      s.phase = .resuming id → s.todo = [] →
      Reaction p fresh s (.resume id none,.fulfilled (.object id))
        {s with phase := .checking,todo := []} [.settle 0 unitResult]
  | write {id x xs} :
      s.phase = .resuming id → s.todo = x :: xs →
      Reaction p fresh s (.resume id (some x),.fulfilled (.object id))
        ⟨.wrapping fresh,xs,s.written ++ [x],some x⟩ (Request fresh xs.head?)
  | equal :
      s.phase = .checking → value s.slot = value p.expected →
      Reaction p fresh s (.inspect,unitResult)
        {s with phase := .notifying unitResult} [.settle 3 unitResult]
  | unequal :
      s.phase = .checking → value s.slot ≠ value p.expected →
      Reaction p fresh s (.inspect,unitResult)
        {s with phase := .notifying (.rejected (.testError 0))}
        [.settle 3 (.rejected (.testError 0))]
  | fulfilled {v} :
      s.phase = .notifying (.fulfilled v) →
      Reaction p fresh s (.notify,.fulfilled v) {s with phase := .reported v} [.settle 4 unitResult]
  | rejected {e} :
      s.phase = .notifying (.rejected e) →
      Reaction p fresh s (.notify,.rejected e) {s with phase := .reported e} [.settle 4 unitResult]

def rules (p : Program) : PromiseSpec.Client Tag Cursor where
  start x ops := x = ⟨.wrapping 1,p.values,[],none⟩ ∧
    ops = [.alloc,.alloc,.alloc,.settle 2 (.fulfilled (value p.values.head?)),
      .on 2 (.unwrap 1 p.values.head?),.on 1 (.resume 1 p.values.head?),
      .alloc,.on 0 .inspect,.alloc,.on 3 .notify]
  react := Reaction p
  accept x := x.phase = .reported Async.undef

variable {p : Program} {fresh : Nat} {s t : Cursor} {job : Job} {ops : Commands}

theorem reaction_sound (h : dispatch p fresh s job = some (t,ops)) :
    Reaction p fresh s job t ops := by
  obtain ⟨tag,r⟩ := job
  cases tag with
  | unwrap id item =>
    rw [dispatch,unwrap] at h
    obtain ⟨_,ok,last⟩ := AsyncEdge.bind_some h
    obtain ⟨phase,head,rfl⟩ := AsyncEdge.guard_true ok
    cases last
    exact .unwrap phase head
  | resume id item =>
    rw [dispatch,resume] at h
    obtain ⟨_,ok,last⟩ := AsyncEdge.bind_some h
    obtain ⟨phase,head,rfl⟩ := AsyncEdge.guard_true ok
    cases eq : s.todo with
    | nil =>
      rw [eq] at head last
      cases head
      cases last
      exact .done phase eq
    | cons x xs =>
      rw [eq] at head last
      cases head
      cases last
      exact .write phase eq
  | inspect =>
    rw [dispatch,inspect] at h
    obtain ⟨_,ok,last⟩ := AsyncEdge.bind_some h
    obtain ⟨phase,rfl⟩ := AsyncEdge.guard_true ok
    unfold assertion at last
    by_cases eq : value s.slot = value p.expected
    · rw [ite_eq_left ((Async.Value.same_iff _ _).mpr eq)] at last
      cases last
      exact .equal phase eq
    · rw [ite_eq_right (fun same => eq ((Async.Value.same_iff _ _).mp same))] at last
      cases last
      exact .unequal phase eq
  | notify =>
    rw [dispatch,notify] at h
    obtain ⟨_,ok,last⟩ := AsyncEdge.bind_some h
    have phase := AsyncEdge.guard_true ok
    cases last
    cases r with
    | fulfilled => exact .fulfilled phase
    | rejected => exact .rejected phase

theorem Reaction.execute (ok : Reaction p fresh s job t ops) :
    dispatch p fresh s job = some (t,ops) := by
  cases ok with
  | unwrap phase head =>
    rw [dispatch,AsyncHead.unwrap,AsyncEdge.allowed (And.intro phase ⟨head,rfl⟩)]
    rfl
  | done phase todo =>
    rw [dispatch,resume,todo,AsyncEdge.allowed (And.intro phase ⟨rfl,rfl⟩)]
    rfl
  | write phase todo =>
    rw [dispatch,resume,todo,AsyncEdge.allowed (And.intro phase ⟨rfl,rfl⟩)]
    rfl
  | equal phase eq =>
    rw [dispatch,inspect,AsyncEdge.allowed (And.intro phase rfl)]
    unfold assertion
    rw [ite_eq_left ((Async.Value.same_iff _ _).mpr eq)]
    rfl
  | unequal phase diff =>
    rw [dispatch,inspect,AsyncEdge.allowed (And.intro phase rfl)]
    unfold assertion
    rw [ite_eq_right (fun h => diff ((Async.Value.same_iff _ _).mp h))]
    rfl
  | fulfilled phase | rejected phase =>
    rw [dispatch,notify,AsyncEdge.allowed phase]
    rfl

theorem implements (p : Program) : PromiseSpec.Implements p.driver (rules p) := by
  refine ⟨?_,fun _ _ _ _ _ => ⟨reaction_sound,Reaction.execute⟩,fun _ => decide_eq_true_iff⟩
  intro x ops
  constructor
  · intro h
    change launch p = some (x,ops) at h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,tok,parsed,h⟩
    exact ⟨ts,p,tok,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,h⟩⟩
  · rintro ⟨ts,p,tok,parsed,h⟩
    obtain ⟨_,accepted⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨_,_,_,tok,parsed,accepted⟩

end JsProof.Test262.AsyncHead
