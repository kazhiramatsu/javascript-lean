import JSitePlainTerms

/-!
Preservation of the ES5 value domain by reads and writes. No heap
reachability hypothesis is needed. Updating a record only requires the
payload of the installed descriptor, independently of its property key.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {o s x l k e v : T}

theorem Record.put {a : Objects.Object} {d : Descriptor} (r : Record a) (key : Key)
    (g : Property d) : Record (a.put key d) := by
  intro q b found
  by_cases eq : q = key
  · rw [eq,Object.own_put] at found
    exact Option.some.inj found ▸ g
  · rw [Object.own_put_other _ eq] at found
    exact r _ _ found

theorem Record.erase {a : Objects.Object} (r : Record a) (key : Key) : Record (a.erase key) := by
  intro q b found
  by_cases eq : q = key
  · rw [eq,Object.own_erase] at found
    cases found
  · rw [Object.own_erase_other _ eq] at found
    exact r _ _ found

theorem Free.fresh (h : Free x) (p : T) : Free (newObject p x) := by
  apply node
  exact ⟨(by intro k d g; cases g),h,trivial,trivial⟩

theorem Free.slot (h : Free o) (key : String) : Free (Concrete.slot o key) := by
  unfold Concrete.slot
  split
  · rename_i a _
    split
    · cases a.prototype <;> trivial
    · trivial
    · exact h.part 1
    · apply (h.part 2).read
      split <;> trivial
  · trivial

theorem Free.install (h : Free o) (key : String) (g : Free v) :
    Free (setSlot o key v) := by
  have m := (h.part 2).remove (atom key)
  have b := h.change 2 m
  unfold setSlot
  dsimp only
  split
  · exact b
  · apply b.change
    apply node
    apply FreeList.each
    intro t mem
    rcases List.mem_cons.mp (List.mem_mergeSort.mp mem) with eq | tail
    · subst t
      exact Free.both (x := atom key) trivial g
    · exact m.parts.item tail

def Entries : List (String × T) → Prop
  | [] => True
  | (_,v)::xs => Free v ∧ Entries xs

theorem Free.installAll (h : Free o) {xs} (g : Entries xs) : Free (setSlots o xs) := by
  induction xs generalizing o with
  | nil => exact h
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    exact ih (h.install k g.1) g.2

theorem Free.modify (h : Free o) {f : Object → Object} (step : ∀ a, Record a → Record (f a)) :
    Free (Concrete.modify o f) := by
  unfold Concrete.modify
  split
  · rename_i a eq
    have hv := h.part 0
    rw [eq,Free] at hv
    exact h.change 0 (by rw [Free]; exact step _ hv)
  · trivial

theorem Free.getObj (h : Free s) (k : T) : Free (Concrete.getObj s k) :=
  (h.part 0).read k (by trivial)

theorem Free.store (h : Free s) (key : Free l) (g : Free o) : Free (Concrete.store s l o) :=
  h.change 0 ((h.part 0).put key g)

theorem Free.envWrite (h : Free s) (key : Free l) (g : Free e) : Free (Concrete.envWrite s l e) :=
  h.change 1 ((h.part 1).put key g)

theorem Free.allocEnv (h : Free s) (lex : Free l) (g : Free e) : Free (Concrete.allocEnv s l e) := by
  unfold Concrete.allocEnv
  split
  · apply Free.both
    · exact node ⟨trivial,lex.parts⟩
    · exact (h.change 2 (by trivial)).envWrite (by trivial) g
  · trivial

theorem Free.callSlot (h : Free s) (k : T) : Free (Concrete.callSlot s k) := by
  unfold Concrete.callSlot
  split
  · exact (h.getObj _).slot _
  · trivial

end JsProof.JSCert.Typed.NoSymbols
