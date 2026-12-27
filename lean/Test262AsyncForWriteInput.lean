import Test262AsyncForWriteModel

/-!
Every admitted input has a concrete origin in the freshly evaluated
singleton array. At function exit only the implicit arguments binding
may be hidden. All ordinary assignments retain their post-state values.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (State global lookup_here lookup_there)
open Async (bind_some)

theorem clear_here (gs : List (String × Destructuring.Value)) :
    Destructuring.lookup "arguments" (clear gs) = none := by
  induction gs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨x,v⟩
    rw [clear]
    by_cases eq : x = "arguments"
    · rw [ite_eq_left eq]; exact ih
    · rw [ite_eq_right eq,lookup_there (Ne.symm eq)]
      exact ih

theorem clear_other {x : String} (ne : x ≠ "arguments")
    (gs : List (String × Destructuring.Value)) :
    Destructuring.lookup x (clear gs) = Destructuring.lookup x gs := by
  induction gs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨y,v⟩
    rw [clear]
    by_cases eq : y = "arguments"
    · subst y
      rw [ite_eq_left rfl,lookup_there ne]
      exact ih
    · rw [ite_eq_right eq]
      by_cases selected : x = y
      · subst y; rw [lookup_here,lookup_here]
      · rw [lookup_there selected,lookup_there selected]; exact ih

theorem arguments_enter (s : State) :
    global (enter true s) "arguments" = some (.obj s.nextId) :=
  lookup_here _ _ _

theorem arguments_restored (old : Option Destructuring.Value) (s : State) :
    global (outside true old s) "arguments" = old := by
  cases old with
  | none => exact clear_here _
  | some => exact lookup_here _ _ _

theorem outside_other (slot : Bool) (old : Option Destructuring.Value) (s : State)
    {x : String} (ne : x ≠ "arguments") :
    global (outside slot old s) x = global s x := by
  cases slot with
  | false => rfl
  | true =>
    cases old with
    | none => exact clear_other ne _
    | some v => exact (lookup_there ne v _).trans (clear_other ne _)

theorem outside_heap (slot : Bool) (old : Option Destructuring.Value) (s : State) :
    (outside slot old s).heap = s.heap ∧ (outside slot old s).nextId = s.nextId ∧
    (outside slot old s).history = s.history ∧ (outside slot old s).checks = s.checks := by
  cases slot <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem payload_origin {s : State} {v item : Destructuring.Value}
    (h : payload s v = some item) :
    s.arrayMethod = .standard ∧ safe s item = true ∧
    ∃ id, v = .obj id ∧ Destructuring.lookup id s.heap = some (.array [item]) := by
  unfold payload at h
  cases method : s.arrayMethod <;> rw [method] at h
  · cases v with
    | obj id =>
      obtain ⟨cell,source,h⟩ := bind_some h
      cases cell with
      | array xs =>
        cases xs with
        | nil => cases h
        | cons x rest =>
          cases rest with
          | cons => cases h
          | nil =>
            dsimp only at h
            cases ok : safe s x <;> rw [ok] at h <;> cases h
            exact ⟨rfl,ok,id,rfl,source⟩
      | _ => cases h
    | _ => cases h
  · cases h
  · cases h

theorem safe_object {s : State} {id : Nat} (h : safe s (.obj id) = true) :
    ∃ cell, Destructuring.lookup id s.heap = some cell ∧ AsyncForBinding.plain cell = true := by
  rw [safe] at h
  cases found : Destructuring.lookup id s.heap <;> rw [found] at h
  · cases h
  · exact ⟨_,rfl,h⟩

theorem transported (p : Program) (v : Destructuring.Value) :
    ((AsyncGen.fresh (protocol p v)).wrap (some (transport v))).1 = wire v := by
  cases v <;> rfl

structure Supplied (strict helpers : Bool) (p : Program) (x : Input) : Prop where
  mode : allowed p strict helpers = true
  origin : ∃ prepared id,
    Destructuring.Sequence Destructuring.Write.declaration (Destructuring.Write.begin p.loop)
      p.loop.setup prepared ∧
    x.outer = global prepared "arguments" ∧
    (Destructuring.expression "" p.loop.argument).run (enter p.argumentsSlot prepared) =
      some (.ok (.obj id),x.data) ∧ Destructuring.lookup id x.data.heap = some (.array [x.value])
  counter : global x.data "iterCount" = some (.num 0)
  ordinary : x.data.arrayMethod = .standard
  admitted : safe x.data x.value = true

theorem supplied {p strict helpers x} (h : initial p strict helpers = some x) :
    Supplied strict helpers p x := by
  unfold initial at h
  cases ok : allowed p strict helpers <;> rw [ok] at h
  · cases h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨⟨completion,s⟩,setup,h⟩ := bind_some h
  cases completion with
  | error => cases h
  | ok u =>
    cases u
    obtain ⟨⟨result,d⟩,arg,h⟩ := bind_some h
    cases result with
    | error => cases h
    | ok v =>
      obtain ⟨_,guarded,h⟩ := bind_some h
      obtain ⟨_,got,h⟩ := bind_some h
      cases h
      obtain ⟨standard,admitted,id,rfl,source⟩ := payload_origin got
      have counter : global d "iterCount" = some (.num 0) := by
        by_cases eq : global d "iterCount" = some (.num 0)
        · exact eq
        · simp only [guard,eq] at guarded
          cases guarded
      exact ⟨ok,⟨s,id,Destructuring.sequence_iff.mp setup,rfl,arg,source⟩,counter,standard,admitted⟩

end JsProof.Test262.AsyncForWrite
