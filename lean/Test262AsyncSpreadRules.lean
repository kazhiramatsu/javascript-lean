import Test262AsyncSpreadReactionRules

/-!
Complete initialization, scheduler and callback correspondence for async generator spread, in the ordinary and compareArray script profiles.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncSpread
open Async (Outcome unitResult)

open AsyncEdge (bind_some guard_true allowed)

/-- Reserve one capability per remaining request, then subscribe to the
last result and to its child. Only the multiple-spread case has the
additional handoff call. -/
def schedule (scene : Scene) (q : Pause) : List Op :=
  let tail := scene.inputs.length
  let first := if scene.bridge then Tag.handoff (tail+2) else Tag.check (tail+2)
  let second := if scene.bridge then Tag.recover (tail+3) else Tag.done (tail+3)
  [.alloc,.alloc,.settle 1 (.fulfilled q.value.value),.on 1 (.warm 0)] ++
    List.replicate tail .alloc ++ [.alloc,.on (tail+1) first,.alloc,.on (tail+2) second]

theorem start_layout (scene : Scene) (q : Pause) :
    [.alloc] ++ awaited 1 0 q ++ allocate scene.initial.tail ++
      subscriptions (scene.inputs.length+1) (scene.inputs.length+2) scene.bridge =
    schedule scene q := by cases scene <;> rfl

def Entered (scene : Scene) (d : Data) (ops : List Op) :=
  ∃ q, beginBody scene.literal = some q ∧
    d = {pause := q,issued := scene.initial,pending := scene.initial,calls := 1} ∧
    ops = schedule scene q

variable {p : Program} {scene : Scene} {d : Data} {ops : List Op}

theorem enter_iff : enter scene = some (d,ops) ↔ Entered scene d ops := by
  unfold enter
  constructor
  · intro h
    obtain ⟨q,started,h⟩ := bind_some h
    cases h
    exact ⟨_,started,rfl,start_layout scene q⟩
  · rintro ⟨q,start,rfl,rfl⟩
    rw [start,← start_layout]
    rfl

def Start (p : Program) (d : Data) (ops : List Op) :=
  AsyncDelegate.select p.form = some p.form.selection ∧ Entered p.scene d ops ∧ p.count = 1

theorem launch_iff : launch p = some (d,ops) ↔ Start p d ops := by
  unfold launch
  constructor
  · intro h
    obtain ⟨_,sel,h⟩ := bind_some h
    obtain ⟨_,chosen,h⟩ := bind_some h
    obtain ⟨⟨x,actions⟩,inside,h⟩ := bind_some h
    obtain ⟨_,count,last⟩ := bind_some h
    cases last
    have init := enter_iff.mp inside
    refine ⟨sel.trans (congrArg some (guard_true chosen)),init,?_⟩
    obtain ⟨q,_,eq,_⟩ := init
    have h : decide (d.calls = p.count) = true := guard_true count
    rw [eq] at h
    exact (of_decide_eq_true h).symm
  · rintro ⟨sel,start,count⟩
    have run := enter_iff.mpr start
    obtain ⟨_,_,eq,_⟩ := start
    rw [sel,run]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq,count]
    rfl

def rules (p : Program) : PromiseSpec.Client Tag Data where
  start := Start p
  react f x job t ops := ∃ y, Reaction p f x job y ops ∧ t = {y with path := x.path ++ [job.1]}
  accept d := d.pending = [] ∧ d.calls = 1 ∧ d.pause.frame = .yielded ∧
    d.path = p.scene.order ∧ d.replied = p.scene.replies ∧
    d.tested = some true ∧ d.signals = [Async.undef]

theorem finished_iff {f : Frame} : finished f = true ↔ f = .yielded := by
  cases f <;> simp [finished]

theorem implements (p : Program) : PromiseSpec.Implements p.driver (rules p) := by
  refine ⟨fun _ _ => launch_iff,fun _ _ _ _ _ => record_iff,?_⟩
  intro x
  change p.scene.accept x = true ↔ _
  rw [Scene.accept,decide_eq_true_iff,finished_iff]
  rfl

def Interpreted (helper strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    p.compareHelper = helper ∧ PromiseSpec.Conforms (rules p) jobs

theorem interpreted_iff {helper strict source} :
    Interpreted helper strict source ↔ Pass helper strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,member,accepted⟩
    exact ⟨ts,p,lex,parsed,member,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,member,h⟩
    obtain ⟨_,accepted⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨_,_,_,lex,parsed,member,accepted⟩

end JsProof.Test262.AsyncSpread
