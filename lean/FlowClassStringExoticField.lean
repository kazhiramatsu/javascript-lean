import FlowClassStringExoticBox

/-! An optional write is only made to a constructed wrapper. It
    must succeed through Set and produce an own, fresh data property on
    that same wrapper. Testing an inherited read is not sufficient. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

def assigned (k : Key) (v : Objects.Value) : Code Unit :=
  (set silent freshId k v (.object freshId) 3).bind fun out =>
    (expectTrue (decide (out = .normal true))).bind fun _ =>
    .read fun h => fetch (h.node freshId) fun o =>
      expectTrue (decide (o.own k = some (.fresh v)))

theorem assigned_iff {k v h t} :
    Runs machine (assigned k v) h () t ↔
      (∀ call : Calls State, Objects.Set call h freshId k v (.object freshId) 3 (.normal true,t)) ∧
      ∃ o, t.node freshId = some o ∧ o.own k = some (.fresh v) := by
  rw [assigned,Runs.bind_iff]
  constructor
  · rintro ⟨reply,u,wrote,rest⟩
    obtain ⟨_,_,check,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨yes,eq⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true yes
    cases eq
    rw [Runs.read_iff] at last
    cases hit : u.node freshId with
    | none => rw [hit] at last; cases last
    | some o =>
      rw [hit] at last
      obtain ⟨owns,rfl⟩ := (Confirms.test ..).run.mp last
      exact ⟨Flow.NoAccessors.write_iff.mp wrote,o,hit,of_decide_eq_true owns⟩
  rintro ⟨wrote,o,hit,own⟩
  refine ⟨_,_,Flow.NoAccessors.write_iff.mpr wrote,
    .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩) ?_⟩
  rw [Runs.read_iff,hit]
  exact (Confirms.test ..).run.mpr ⟨decide_eq_true own,rfl⟩

def update (p : Setup) : Code Unit :=
  match p.write with
  | none => .done ()
  | some (name,d) => (expectTrue (p.construct && DescriptorScripts.freshField name)).bind
      fun _ => assigned (.string name) (.primitive d)

theorem update_iff {p} : Runs machine (update p) (heap p.text) () p.after ↔ p.Stored := by
  rw [update,Setup.Stored]
  cases w : p.write with
  | none =>
    have eq : p.after = heap p.text := by rw [Setup.after,w]
    exact ⟨fun _ => eq,fun _ => by rw [eq]; exact .done⟩
  | some pair =>
    obtain ⟨name,d⟩ := pair
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp first
      obtain ⟨mode,valid⟩ := (Bool.and_eq_true ..).mp yes
      exact ⟨mode,valid,assigned_iff.mp last⟩
    rintro ⟨mode,valid,wrote⟩
    exact ⟨_,_,(Confirms.test ..).run.mpr ⟨(Bool.and_eq_true ..).mpr ⟨mode,valid⟩,rfl⟩,
      assigned_iff.mpr wrote⟩

def provision (p : Setup) : Code Unit := (box p).bind fun _ => update p

theorem provision_iff {p} : Runs machine (provision p) initial () p.after ↔
    Created p.text ∧ p.Stored := by
  rw [provision,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,built,wrote⟩
    obtain ⟨made,rfl⟩ := box_iff.mp built
    exact ⟨made,update_iff.mp wrote⟩
  exact fun ⟨made,wrote⟩ => ⟨_,_,boxed _ made,update_iff.mpr wrote⟩

end JsProof.Test262.StringExotic.ExoticFlow
