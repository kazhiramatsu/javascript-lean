import Test262PromiseDictionaryLedgerStep

/-!
Bounds and callback identity hold for arbitrary slot lists and indices. In particular, a fresh synchronous callback cannot discharge the loop sentinel. The second callback for a settled slot is ignored even if the first call used the other function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryLedger
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

variable {op : Variant} {s t : State} {e : Event} {pulse : Signal}

theorem State.Valid.positive (ok : s.Valid) (openLoop : s.scanning = true) :
    0 < s.remaining := by
  rw [ok,openLoop]
  exact Nat.succ_pos _

theorem State.Valid.finished (ok : s.Valid) (zero : s.remaining = 0) :
    s.scanning = false ∧ holes s.entries = 0 := by
  cases openLoop : s.scanning with
  | false =>
    rw [ok,openLoop] at zero
    exact ⟨rfl,zero⟩
  | true =>
    have positive := ok.positive openLoop
    rw [zero] at positive
    cases positive

theorem State.Valid.add (ok : s.Valid) (yes : s.scanning = true) (k : Key) :
    (s.add k).Valid := by
  change s.remaining + 1 = holes (s.entries ++ [⟨k,none⟩]) + 1
  rw [ok,yes,append_hole]; rfl

theorem State.Valid.close (ok : s.Valid) (yes : s.scanning = true) :
    s.close.Valid := by
  change s.remaining - 1 = holes s.entries
  rw [ok,yes]; rfl

theorem State.Valid.first {i k} (ok : s.Valid) (fresh : locate s.entries i = some ⟨k,none⟩)
    (op : Variant) (b : Bool) (v : V) : (s.fire op i b v).Valid ∧ 0 < s.remaining := by
  let item := (materialize s.heap op b v).1
  have relation := (filled_at item fresh).2
  change (s.remaining - 1 = holes (fill s.entries i item) + (if s.scanning then 1 else 0)) ∧ _
  rw [ok,relation]
  cases s.scanning <;> exact ⟨rfl,Nat.succ_pos _⟩

structure Released (s : State) (pulse : Signal) (t : State) : Prop where
  entries : t.entries = s.entries
  scanning : t.scanning = s.scanning
  remaining : t.remaining = s.remaining
  zero : pulse.fires = true ↔ t.remaining = 0
  object : ∀ id, pulse = .resolve id →
    ∃ o, s.heap.node id = none ∧ t.heap.node id = some o ∧ dictionary t.entries = some o

theorem released (ok : release s = some (pulse,t)) : Released s pulse t := by
  unfold release at ok
  by_cases h : s.remaining = 0
  · rw [ite_eq_left h] at ok
    cases created : dictionary s.entries with
    | none => rw [created] at ok; cases ok
    | some o =>
      rw [created] at ok
      cases ok
      refine ⟨rfl,rfl,rfl,⟨fun _ => h,fun _ => rfl⟩,?_⟩
      intro id eq
      cases eq
      exact ⟨o,s.heap.allocate_fresh o,s.heap.node_allocate o,created⟩
  · rw [ite_eq_right h] at ok
    cases ok
    exact ⟨rfl,rfl,rfl,⟨nofun,fun x => (h x).elim⟩,fun _ x => nomatch x⟩

theorem Released.valid (h : Released s pulse t) (ok : s.Valid) : t.Valid := by
  unfold State.Valid
  rw [h.remaining,h.scanning,h.entries]
  exact ok

theorem Step.valid (h : Step op s e pulse t) (ok : s.Valid) : t.Valid := by
  cases h with
  | add openLoop => exact ok.add openLoop _
  | close openLoop action => exact (released action).valid (ok.close openLoop)
  | direct _ => exact ok
  | repeated _ _ => exact ok
  | first _ fresh action => exact (released action).valid (ok.first fresh _ _ _).1

def Event.keys : Event → List Key
  | .add k => [k]
  | _ => []

theorem Step.keys (h : Step op s e pulse t) : t.keys = s.keys ++ e.keys := by
  cases h with
  | add openLoop => exact List.map_append
  | close openLoop action =>
    unfold State.keys
    rw [(released action).entries]
    exact (List.append_nil _).symm
  | direct _ => exact (List.append_nil _).symm
  | repeated _ _ => exact (List.append_nil _).symm
  | first _ fresh action =>
    unfold State.keys
    rw [(released action).entries]
    exact (filled_keys _ _ _).trans (List.append_nil _).symm

theorem Step.keeps {i k old} (h : Step op s e pulse t)
    (slot : locate s.entries i = some ⟨k,some old⟩) :
    locate t.entries i = some ⟨k,some old⟩ := by
  cases h with
  | add openLoop => exact append_preserves _ slot
  | close openLoop action => rw [(released action).entries]; exact slot
  | direct _ => exact slot
  | repeated _ _ => exact slot
  | @first _ j _ _ _ _ _ fresh action =>
    rw [(released action).entries]
    have ne : j ≠ i := by
      intro eq
      subst j
      rw [slot] at fresh
      cases fresh
    exact (filled_other _ _ ne).trans slot

theorem settled_twice {i k} {b : Bool} {v : V}
    (fresh : locate s.entries i = some ⟨k,none⟩)
    (first : step .settled s (.call i b v) = some (pulse,t)) (next : Bool) (x : V) :
    step .settled t (.call i next x) = some (.silent,t) := by
  have h := step_iff.mp first
  cases h with
  | direct bad => cases bad.1
  | repeated _ hit => rw [fresh] at hit; cases hit
  | first _ _ out =>
    apply step_iff.mpr
    have atHit := (filled_at (materialize s.heap .settled b v).1 fresh).1
    refine Step.repeated (k:=k) (old:=(materialize s.heap .settled b v).1) (fun bad => nomatch bad.1) ?_
    rw [(released out).entries]
    exact atHit

theorem forward_all (s : State) (i : Nat) (v : V) :
    step .all s (.call i true v) = some (.reject v,s) := rfl
end JsProof.Test262.PromiseDictionaryLedger
