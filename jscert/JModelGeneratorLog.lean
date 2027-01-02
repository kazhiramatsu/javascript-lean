import JModelGeneratorCell

/-!
Keep values and assignment effects for each reached closure call. A
caught type error, a changed property and an ignored write are distinct
observations even when the script continues after all three.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CaptureCell
open Flow.Linear AsyncMachine Test262
open AsyncNamedScope (Effect)
open GeneratorMeta (V)
open GeneratorCapture.Names (World Origin Action Step Walk Expect probe set)

inductive Event where
  | read (origin : Origin) (v : V)
  | write (origin : Origin) (result : Effect)

def command (strict : Bool) : Action → Code World Event
  | .check site want =>
    (lookup site).bind fun v => .read fun s =>
      insist (decide (v = want.value s)) (.done (.read site v))
  | .setNull site catches =>
    (assign strict site (.primitive .null)).bind fun result =>
      insist (decide (result = .typeError ↔ catches = true)) (.done (.write site result))

variable {s t : World} {strict : Bool} {site : Origin} {want : Expect} {catches : Bool}
  {e : Event} {a : Action}

theorem compare : Ends (command strict (.check site want)) s e t ↔
    probe s site = some (want.value s) ∧ e = .read site (want.value s) ∧ s = t := by
  rw [command,AsyncMachine.bind]
  constructor
  · rintro ⟨v,u,seen,check⟩
    rw [relation,runs_iff,lookup_eq] at seen
    cases eq : probe s site with
    | none => rw [eq] at seen; cases seen
    | some x =>
      rw [eq,Option.map_some] at seen
      cases seen
      rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_eq] at check
      obtain ⟨rfl,stop⟩ := check
      cases relation.mp stop
      exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hit,rfl,rfl⟩
    refine ⟨want.value s,s,?_,?_⟩
    · rw [relation,runs_iff,lookup_eq,hit]; rfl
    · rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_eq]
      exact ⟨rfl,relation.mpr .done⟩

theorem write : Ends (command strict (.setNull site catches)) s e t ↔
    ∃ result, set strict s site (.primitive .null) = some (result,t) ∧
      (result = Effect.typeError ↔ catches = true) ∧ e = .write site result := by
  rw [command,AsyncMachine.bind]
  constructor
  · rintro ⟨result,u,change,check⟩
    rw [relation,runs_iff,assign_effect] at change
    rw [AsyncMachine.checked,decide_eq_true_eq] at check
    cases relation.mp check.2
    exact ⟨_,change,check.1,rfl⟩
  · rintro ⟨result,change,agrees,rfl⟩
    refine ⟨result,t,?_,?_⟩
    · rw [relation,runs_iff,assign_effect]; exact change
    · rw [AsyncMachine.checked,decide_eq_true_eq]
      exact ⟨agrees,relation.mpr .done⟩

theorem step : (∃ event, Ends (command strict a) s event t) ↔ GeneratorCapture.Names.Step strict s a t := by
  constructor
  · rintro ⟨event,done⟩
    cases a with
    | check =>
      obtain ⟨hit,_,rfl⟩ := compare.mp done
      exact .read hit
    | setNull =>
      obtain ⟨_,change,ok,_⟩ := write.mp done
      exact .write change ok
  · intro h
    cases h with
    | read hit => exact ⟨_,compare.mpr ⟨hit,rfl,rfl⟩⟩
    | write change ok => exact ⟨_,write.mpr ⟨_,change,ok,rfl⟩⟩

def script (strict : Bool) (actions : List Action) := Flow.Events.compile (command strict) actions

variable {xs ys : List Action} {es : List Event}

theorem walked : (∃ events, Ends (script strict xs) s events t) ↔ Walk strict s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · rintro ⟨_,run⟩; cases relation.mp run; exact .done
    · intro h; cases h; exact ⟨_,relation.mpr .done⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨_,run⟩
      obtain ⟨_,_,_,one,tail,_⟩ := Flow.Events.cons.mp (relation.mp run)
      exact .next (step.mp ⟨_,relation.mpr one⟩) (ih.mp ⟨_,relation.mpr tail⟩)
    · intro h
      cases h with
      | next first rest =>
        obtain ⟨_,one⟩ := step.mpr first
        obtain ⟨_,tail⟩ := ih.mpr rest
        exact ⟨_,relation.mpr (Flow.Events.cons.mpr ⟨_,_,_,relation.mp one,relation.mp tail,rfl⟩)⟩

theorem append : Ends (script strict (xs ++ ys)) s es t ↔
    ∃ a u b, Ends (script strict xs) s a u ∧ Ends (script strict ys) u b t ∧
      es = a ++ b := Flow.Events.trace_append

theorem count (h : Ends (script strict xs) s es t) :
    es.length = xs.length := Flow.Events.length (relation.mp h)

end JsProof.JSCert.Registered.CaptureCell
