import FlowComponent

/-! Run a component with a saved client state. Every tagged request
chooses its own expansion. A shared invocation retains the new store,
while an isolated invocation explicitly restores the caller's store.
Use isolation only for a profile whose temporary realm cannot escape. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.LocalRealm

abbrev Code (C L S Q R A : Type) := Plan (L × S) (C × Q) R A
variable {C L S Q R A : Type}

def part (c : C) : Component S Q R (L × S) (C × Q) R where
  view := Prod.snd
  put := fun w t => (w.1,t)
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := fun q => (c,q)
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def expand (e : C → Expansion S Q R) : Expansion (L × S) (C × Q) R :=
  fun (c,q) => (part c).lift id (e c q)

def share (c : C) (p : Plan S Q R A) : Code C L S Q R A := (part c).lift id p

def isolated (c : C) (s : S) (p : Plan S Q R A) : Code C L S Q R A :=
  .read fun w => .write (w.1,s) ((share c p).bind fun a => .write w (.done a))

def modify (f : L → L) : Code C L S Q R Unit :=
  .read fun w => .write (f w.1,w.2) (.done ())

variable {e : C → Expansion S Q R} {c : C} {w z : L × S}
  {p : Plan S Q R A} {s : S} {a : A}

theorem fits (e : C → Expansion S Q R) (c : C) :
    (part c).Fits (plain (e c)) (plain (expand (L := L) e)) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem share_iff :
    Runs (plain (expand e)) (share c p) w a z ↔
      Runs (plain (e c)) p w.2 a z.2 ∧ w.1 = z.1 := by
  rw [share,(fits e c).runs_iff]
  apply and_congr_right
  intro _
  obtain ⟨l,a⟩ := w
  obtain ⟨r,b⟩ := z
  change ((l,b) = (r,b)) ↔ l = r
  rw [Prod.mk.injEq,and_iff_left rfl]

theorem isolated_iff :
    Runs (plain (expand e)) (isolated c s p) w a z ↔
      (∃ t, Runs (plain (e c)) p s a t) ∧ w = z := by
  rw [isolated,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,last⟩
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp (Runs.write_iff.mp last)
    exact ⟨⟨u.2,(share_iff.mp first).1⟩,eq⟩
  · rintro ⟨⟨t,ran⟩,rfl⟩
    exact ⟨a,(w.1,t),share_iff.mpr ⟨ran,rfl⟩,.write .done⟩

theorem modify_iff {f : L → L} :
    Runs (plain (expand e)) (modify f) w () z ↔ (f w.1,w.2) = z := by
  rw [modify,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

theorem isolated_trace :
    VM.Trace (expand e) (VM.start (isolated c s p) w) (VM.start (.done a) z) ↔
      (∃ t, VM.Trace (e c) (VM.start p s) (VM.start (.done a) t)) ∧ w = z := by
  rw [VM.execution_iff,isolated_iff]
  exact and_congr_left fun _ => exists_congr fun _ => VM.execution_iff.symm

end JsProof.Flow.LocalRealm
