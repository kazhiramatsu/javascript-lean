import Test262AsyncDelegateEffects

/- Preservation through promise resolution, thenable jobs, awaited
   methods and abrupt completions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

theorem then_changes (q : Setup) (h : Store) : Traced q h (resolveThen q h) := by
  rw [resolveThen]
  cases e : read q h .thenKey with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨r,t⟩
    have got := (read_changes _ _ _).after e
    dsimp only [Bind.bind,Option.bind]
    cases r with
    | normal v =>
      cases v with
      | object fn => dsimp only; cases callable q fn <;> exact got
      | _ => exact got
    | typeError => exact got
    | throwValue v =>
      dsimp only
      cases fault (.throwValue v) <;> first | exact True.intro | exact got

theorem prepare_changes (q : Setup) (h : Store) (r : Reply) :
    Traced q h (prepare q h r) := by
  cases r with
  | normal v =>
    cases v with
    | primitive => exact Changes.refl _ _
    | symbol => exact True.intro
    | object n =>
      match n with
      | 2 => exact then_changes q h
      | 0 | 1 | _+3 => exact True.intro
  | typeError => exact Changes.refl _ _
  | throwValue v =>
    change Traced q h (do return (Motion.immediate (← fault (.throwValue v)),h))
    cases fault (.throwValue v) <;> first | exact True.intro | exact Changes.refl _ _

theorem start_changes (q : Setup) : Traced q (initial q) (start q) := by
  rw [start]
  cases e : acquire q (initial q) with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨v,t⟩
    exact ((acquire_changes _ _).after e).before (prepare_changes q t v)

theorem host_changes (q : Setup) (h : Store) (fn : Nat) : Traced q h (thenJob q h fn) := by
  rw [thenJob]
  have ran := call_changes q h fn (.object 2) [.object 7,.object 8]
  cases e : call q fn (.object 2) [.object 7,.object 8] h with
  | mk r t =>
    rw [e] at ran
    dsimp only
    cases fault r <;> first | exact True.intro | exact ran

theorem value_changes (q : Setup) (h : Store) (done : Bool) :
    Traced q h (inspectValue q h done) := by
  rw [inspectValue]
  cases e : read q h .value with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨r,t⟩
    have got := (read_changes _ _ _).after e
    dsimp only [Bind.bind,Option.bind]
    cases r with
    | normal v =>
      cases v with
      | primitive x =>
        cases x with
        | number => cases done <;> exact got
        | _ => exact True.intro
      | _ => exact True.intro
    | typeError => exact got
    | throwValue v =>
      dsimp only
      cases fault (.throwValue v) <;> first | exact True.intro | exact got

theorem inspect_changes (q : Setup) (h : Store) : Traced q h (inspectResult q h) := by
  rw [inspectResult]
  cases e : read q h .done with
  | none => exact True.intro
  | some out =>
    rcases out with ⟨r,t⟩
    have got := (read_changes _ _ _).after e
    dsimp only [Bind.bind,Option.bind]
    cases r with
    | normal v =>
      cases v with
      | primitive x =>
        cases x with
        | flag done => exact got.before (value_changes q t done)
        | _ => exact True.intro
      | _ => exact True.intro
    | typeError => exact got
    | throwValue v =>
      dsimp only
      cases fault (.throwValue v) <;> first | exact True.intro | exact got

theorem resume_changes (q : Setup) (h : Store) (r : Ready) : Traced q h (resume q h r) := by
  cases r with
  | result => exact inspect_changes q h
  | _ => exact Changes.refl _ _

variable {q : Setup} {o : Origin} {t : Process}

theorem Advanced.after_start (r : Advanced q o t) :
    Changes q o.sync t.beforeResume ∧ Changes q t.beforeResume t.final := by
  cases r with
  | immediate => exact ⟨Changes.refl _ _,Changes.refl _ _⟩
  | awaiting _ ran => exact ⟨Changes.refl _ _,(resume_changes _ _ _).after ran⟩
  | deferred _ called ran => exact ⟨(host_changes _ _ _).after called,(resume_changes _ _ _).after ran⟩

structure Retained (q : Setup) (o : Origin) (t : Process) : Prop where
  setup : Changes q (initial q) o.sync
  assimilation : Changes q o.sync t.beforeResume
  resumption : Changes q t.beforeResume t.final
  descriptors : t.final.nodes = (initial q).nodes
  calls : t.final.extra.calls = updates q t.final.extra.effects

theorem Advanced.retained (began : start q = some (o.mode,o.sync))
    (ran : Advanced q o t) : Retained q o t := by
  have init := (start_changes q).after began
  obtain ⟨a,b⟩ := ran.after_start
  obtain ⟨heap,counter⟩ := Changes.whole q t.final ((init.trans a).trans b)
  exact ⟨init,a,b,heap,counter⟩

end JsProof.Test262.AsyncDelegate
