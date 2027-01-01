import FlowClassOrdinaryLookup

/-! Ordinary allocation and individual descriptor edits. A request
    interpreter need not be fixed yet. Each following operation receives
    the heap published by its predecessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryAccess
open Objects (Heap Object ObjectId)

variable {S W Q R A B : Type} {sys : System W Q R} {s t : W}

def fresh (o : Object) : Plan (Heap S) Q R ObjectId :=
  .read fun h =>
    let (id,next) := h.allocate o
    .write next (.done id)

theorem allocated {sys : System (Heap S) Q R} {h t : Heap S}
    {o : Object} {k : ObjectId → Plan (Heap S) Q R A} {a} :
    Runs sys ((fresh o).bind k) h a t ↔
      Runs sys (k (h.allocate o).1) (h.allocate o).2 a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    rw [fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff] at first
    obtain ⟨rfl,rfl⟩ := first
    exact last
  · exact fun last => ⟨_,_,.read (.write (.done ..)),last⟩

def edit (f : W → Option W) (result : A) : Plan W Q R A :=
  .read fun h => match f h with
    | some u => .write u (.done result)
    | none => .blocked "descriptor edit failed"

theorem edit_iff {f : W → Option W} {result a : A} :
    Runs sys (edit f result) s a t ↔ (do pure (result,← f s)) = some (a,t) := by
  rw [edit,Runs.read_iff]
  cases f s with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some u =>
    change Runs _ (.write u (.done result)) s a t ↔ some (result,u) = some (a,t)
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem edited {f : W → Option W} {result : A} {k : A → Plan W Q R B} {b} :
    Runs sys ((edit f result).bind k) s b t ↔
      ∃ u, f s = some u ∧ Runs sys (k result) u b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,u,first,last⟩
    rw [edit_iff] at first
    cases seen : f s with
    | none => rw [seen] at first; cases first
    | some w =>
      rw [seen] at first
      cases first
      exact ⟨_,rfl,last⟩
  · rintro ⟨_,step,last⟩
    exact ⟨_,_,edit_iff.mpr (by rw [step]; rfl),last⟩

def fetch (x : Option A) : Plan W Q R A :=
  match x with
  | some value => .done value
  | none => .blocked "unavailable value"

theorem fetched {x : Option A} {a} :
    Runs sys (fetch x) s a t ↔ x = some a ∧ s = t := by
  cases x with
  | some _ => rw [fetch,Runs.done_iff,Option.some.injEq]
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def require (P : Prop) [Decidable P] (next : Plan W Q R A) : Plan W Q R A :=
  if P then next else .blocked "condition failed"

theorem required {P : Prop} [Decidable P] {next : Plan W Q R A} {a} :
    Runs sys (require P next) s a t ↔ P ∧ Runs sys next s a t := by
  unfold require
  by_cases ok : P
  · rw [ite_eq_left ok,and_iff_right ok]
  · rw [ite_eq_right ok]
    exact ⟨fun bad => (by cases bad),fun h => False.elim (ok h.1)⟩

end JsProof.Flow.OrdinaryAccess
