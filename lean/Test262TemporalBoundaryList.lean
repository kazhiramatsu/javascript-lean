import Test262TemporalBoundaryCreate

/-!
The declaration trace allocates each input once. Heap extension
preserves every previously computed entry, including across the array
literal allocation. The returned list has the original names and order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

def Stable (slot : Slot α S) := ∀ ⦃x i w c t b⦄, slot x w c i → Extension w c t b → slot x t b i
def Held (slot : Slot α S) (w : World S) (c : Calendars) (xs : List (Entry α)) :=
  ∀ x ∈ xs, slot x.raw.2 w c x.id

inductive Declarations (make : Factory α S) : World S → Calendars → List (Entry α) →
    World S → Calendars → Prop where
  | done : Declarations make w c [] w c
  | more (create : make x w c i u a) (rest : Declarations make u a xs t b) :
      Declarations make w c (⟨(name,x),i⟩::xs) t b

def Available (r : Host) (p : Params) (opt : ObjectId) (w : World S) :=
  Live r p w ∧ OptionAt r.base w opt

def Total (r : Host) (p : Params) (opt : ObjectId) (make : Factory α S)
    (slot : Slot α S) (test : α → Bool) :=
  ∀ w c x, Available r p opt w → test x →
    ∃ i t b, make x w c i t b ∧ slot x t b i ∧ Extension w c t b

structure Made (make : Factory α S) (slot : Slot α S) (w : World S) (c : Calendars)
    (raw : List (String × α)) (xs : List (Entry α)) (t : World S) (b : Calendars) : Prop where
  trace : Declarations make w c xs t b
  inputs : xs.map Entry.raw = raw
  stored : Held slot t b xs
  kept : Extension w c t b

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {α : Type} {xs : List (Entry α)} {slot : Slot α S}
  {opt : ObjectId} {raw : List (String × α)} {make : Factory α S} {test : α → Bool}

theorem Available.keep (h : Available r p opt w) (ex : w.extendsHeap t) :
    Available r p opt t := ⟨h.1.keep ex,h.2.keep ex⟩

theorem durationStable (r : Host) : Stable (durationAt r (S:=S)) :=
  fun _ _ _ _ _ _ h ex => Span.keep h ex.kept

theorem dateStable (r : Host) (p : Params) : Stable (dateAt r p (S:=S)) := by
  intro x i w c t b h ex
  obtain ⟨v,made,slot⟩ := h
  exact ⟨v,made,ex.slots slot⟩

theorem Held.keep (h : Held slot w c xs) (stable : Stable slot) (ex : Extension w c t b) :
    Held slot t b xs := fun x mem => stable (h x mem) ex

theorem declarations (live : Available r p opt w) (c : Calendars) (stable : Stable slot)
    (run : Total r p opt make slot test) (ok : raw.all fun item => test item.2) :
    ∃ xs t b, Made make slot w c raw xs t b := by
  induction raw generalizing w c with
  | nil =>
    exact ⟨[],w,c,.done,rfl,(fun _ h => nomatch h),same (World.unchanged _) c⟩
  | cons raw tail ih =>
    obtain ⟨name,x⟩ := raw
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,u,a,new,ref,ex⟩ := run w c x live first
    obtain ⟨xs,t,b,later⟩ := ih (live.keep ex.kept) a rest
    refine ⟨⟨(name,x),i⟩::xs,t,b,.more new later.trace,?_,?_,ex.trans later.kept⟩
    · rw [List.map_cons,later.inputs]
    · intro y mem
      cases mem with
      | head => exact stable ref later.kept
      | tail _ h => exact later.stored _ h

structure Literal (r : Host) (make : Factory α S) (slot : Slot α S)
    (w : World S) (c : Calendars) (raw : List (String × α)) (xs : List (Entry α))
    (i : ObjectId) (t : World S) (b : Calendars) : Prop where
  trace : ∃ u, Made make slot w c raw xs u b ∧ Dense.Build r u (xs.map Entry.cell) i t
  inputs : xs.map Entry.raw = raw
  array : Dense.Table r t i (xs.map Entry.cell)
  stored : Held slot t b xs
  kept : Extension w c t b

theorem literal (live : Available r p opt w) (c : Calendars) (stable : Stable slot)
    (run : Total r p opt make slot test) (fits : raw.length ≤ Arrays.maxLength)
    (ok : raw.all fun item => test item.2) :
    ∃ xs i t b, Literal r make slot w c raw xs i t b := by
  obtain ⟨xs,u,b,init⟩ := declarations live c stable run ok
  have len : (xs.map Entry.cell).length ≤ Arrays.maxLength := by
    rw [← init.inputs,List.length_map] at fits
    rw [List.length_map]
    exact fits
  obtain ⟨i,t,arr⟩ := Dense.build r u len
  have final := same arr.2.2 b
  exact ⟨xs,i,t,b,⟨u,init,arr⟩,init.inputs,arr.2.1,init.stored.keep stable final,init.kept.trans final⟩

end JsProof.Test262.TemporalBoundary
