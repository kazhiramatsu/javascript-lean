import Test262PromiseDictionaryLedgerLaws

/-!
The lifetime theorem quantifies over all finite schedules, including synchronous and repeated callbacks. Output construction can occur only once, after the enumeration sentinel has gone and every result slot is filled. Rejections forwarded to the native reject function are counted separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryLedger
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

variable {op : Variant} {s t : State} {e : Event} {pulse : Signal}

theorem Step.finished {id : ObjectId} (h : Step op s e (.resolve id) t) (ok : s.Valid) :
    0 < s.remaining ∧ t.remaining = 0 ∧ t.scanning = false ∧ holes t.entries = 0 ∧
    ∃ o, t.heap.node id = some o ∧ o.prototype = none ∧ o.extensible = true ∧
      o.creationOrder = t.keys ∧
      ∀ {k v}, (⟨k,some v⟩ : Entry) ∈ t.entries → o.own k = some (.data v true true true) := by
  have valid := h.valid ok
  have fact : 0 < s.remaining ∧ ∃ u, Released u (.resolve id) t := by
    cases h with
    | close active out => exact ⟨ok.positive active,_,released out⟩
    | first _ fresh out => exact ⟨(ok.first fresh op false .undef).2,_,released out⟩
  obtain ⟨positive,u,out⟩ := fact
  have zero := out.zero.mp rfl
  obtain ⟨noScan,noHoles⟩ := valid.finished zero
  obtain ⟨o,_,atId,created⟩ := out.object id rfl
  exact ⟨positive,zero,noScan,noHoles,o,atId,layout created⟩

theorem Step.idle (h : Step op s e pulse t) (ok : s.Valid) (done : s.remaining = 0) :
    t = s ∧ pulse.fires = false := by
  have stopped := (ok.finished done).1
  cases h with
  | add active => rw [stopped] at active; cases active
  | close active _ => rw [stopped] at active; cases active
  | direct _ | repeated _ _ => exact ⟨rfl,rfl⟩
  | first _ fresh _ =>
    have positive := (ok.first fresh op false .undef).2
    rw [done] at positive; cases positive

theorem Step.no_early (h : Step op s e pulse t) (ok : s.Valid) (scanning : t.scanning = true) :
    pulse.fires = false := by
  cases pulse with
  | silent | reject _ => rfl
  | resolve _ => rw [(h.finished ok).2.2.1] at scanning; cases scanning

inductive Played (op : Variant) : State → List Event → List Signal → State → Prop
  | done {s : State} : Played op s [] [] s
  | next {s : State} {e : Event} {pulse : Signal} {u : State} {events : List Event} {out : List Signal} {t : State} : Step op s e pulse u → Played op u events out t →
      Played op s (e::events) (pulse::out) t

def run (op : Variant) (s : State) : List Event → Option (List Signal × State)
  | [] => some ([],s)
  | e::events => do
    let (pulse,u) ← step op s e
    let (out,t) ← run op u events
    return (pulse::out,t)

def additions : List Event → List Key
  | [] => []
  | e::events => e.keys ++ additions events

def resolutions : List Signal → Nat
  | [] => 0
  | x::xs => if x.fires then resolutions xs + 1 else resolutions xs

variable {events : List Event} {out : List Signal}

theorem played_iff : run op s events = some (out,t) ↔ Played op s events out t := by
  constructor
  · intro h
    induction events generalizing s out with
    | nil => cases h; exact .done
    | cons e tail ih =>
      cases a : step op s e with
      | none => rw [run,a] at h; cases h
      | some pair =>
        obtain ⟨pulse,u⟩ := pair
        rw [run,a] at h
        dsimp only [Option.bind_eq_bind,Option.bind_some] at h
        cases b : run op u tail with
        | none => rw [b] at h; cases h
        | some pair =>
          obtain ⟨xs,r⟩ := pair
          rw [b] at h
          cases h
          exact .next (step_iff.mp a) (ih b)
  · intro plays
    induction plays with
    | done => rfl
    | next one _ ih =>
      rw [run,step_iff.mpr one]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ih]; rfl

theorem Played.keys (p : Played op s events out t) : t.keys = s.keys ++ additions events := by
  induction p with
  | done => exact (List.append_nil _).symm
  | next one _ ih => rw [ih,one.keys,List.append_assoc,additions]

theorem Played.keeps {i k v} (p : Played op s events out t)
    (old : locate s.entries i = some ⟨k,some v⟩) :
    locate t.entries i = some ⟨k,some v⟩ := by
  induction p with
  | done => exact old
  | next one _ ih => exact ih (one.keeps old)

theorem Played.exhausted (p : Played op s events out t) (ok : s.Valid)
    (zero : s.remaining = 0) : t = s ∧ resolutions out = 0 := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | next one _ ih =>
    obtain ⟨rfl,empty⟩ := one.idle ok zero
    obtain ⟨eq,count⟩ := ih ok zero
    exact ⟨eq,by rw [resolutions,empty,count]; rfl⟩

theorem Played.valid (p : Played op s events out t) (ok : s.Valid) : t.Valid := by
  induction p with
  | done => exact ok
  | next one _ ih => exact ih (one.valid ok)

theorem Played.at_most_once (p : Played op s events out t) (ok : s.Valid) :
    resolutions out ≤ 1 := by
  induction p with
  | done => exact Nat.zero_le _
  | @next s e pulse u events out t one rest ih =>
    have after := one.valid ok
    cases pulse with
    | silent | reject _ => exact ih after
    | resolve id =>
      have count := (rest.exhausted after (one.finished ok).2.1).2
      change resolutions out + 1 ≤ 1
      rw [count]; exact Nat.le_refl _

theorem lifetime {h : Store} (ok : run op (begin h) events = some (out,t)) :
    t.Valid ∧ t.keys = additions events ∧ resolutions out ≤ 1 := by
  have played := played_iff.mp ok
  exact ⟨played.valid (begin_valid h),played.keys,played.at_most_once (begin_valid h)⟩

theorem Step.still_waiting (h : Step op s e pulse t) (positive : 0 < s.remaining)
    (quiet : pulse.fires = false) : 0 < t.remaining := by
  cases h with
  | add _ => exact Nat.succ_pos _
  | direct _ | repeated _ _ => exact positive
  | first _ _ fire | close _ fire =>
    apply Nat.pos_of_ne_zero
    intro zero
    have contradiction := (released fire).zero.mpr zero
    rw [quiet] at contradiction
    cases contradiction

theorem Played.resolves_iff (p : Played op s events out t) (ok : s.Valid) (active : 0 < s.remaining) :
    resolutions out = 1 ↔ t.scanning = false ∧ holes t.entries = 0 := by
  induction p with
  | @done s =>
    refine ⟨nofun,fun h => ?_⟩
    rw [ok,h.1,h.2] at active
    cases active
  | @next s e pulse u events out t one rest ih =>
    have after := one.valid ok
    cases pulse with
    | silent | reject _ => exact ih after (one.still_waiting active rfl)
    | resolve id =>
      have zero := (one.finished ok).2.1
      obtain ⟨rfl,count⟩ := rest.exhausted after zero
      exact ⟨fun _ => after.finished zero,fun _ => congrArg Nat.succ count⟩

theorem complete {h : Store} (ok : run op (begin h) events = some (out,t)) :
    resolutions out = 1 ↔ t.scanning = false ∧ holes t.entries = 0 :=
  (played_iff.mp ok).resolves_iff (begin_valid h) (Nat.succ_pos _)

end JsProof.Test262.PromiseDictionaryLedger
