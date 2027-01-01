import FlowTemporalTextReceiver

/-!
Recover the input, including the zero-offset zone identifier, from the
row. The value parsed by the ISO conversion is fixed before the answer
operations run. A valid payload alone cannot replace the zone check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (test_step)

def agrees : Option ISO.Reading → Option ISO.Reading → Bool
  | none,none => true
  | some x,some y => decide (x.payload = y.payload ∧ x.zone = y.zone)
  | _,_ => false

theorem agrees_iff {x y : Option ISO.Reading} : agrees x y = true ↔ x = y := by
  cases x with
  | none => cases y <;> simp only [agrees,reduceCtorEq]
  | some x =>
    cases y with
    | none => simp only [agrees,reduceCtorEq]
    | some y =>
      cases x; cases y
      rw [agrees,decide_eq_true_eq,Option.some.injEq,ISO.Reading.mk.injEq]

def input (p : TemporalText.Program) (e : TemporalText.Example)
    (b : Option ISO.Reading) : Code S ISO.Reading :=
  seq (ensure (decide (e.zone.isSome = p.triples)))
    ((pick (receiver p e)).bind fun bound =>
      seq (ensure (agrees bound b)) (pick (ISO.convert p.action.input e.arg)))

theorem input_iff : Runs sys (input p e b) w v t ↔
    e.zone.isSome = p.triples ∧ receiver p e = some b ∧
      ISO.Parsed p.action.input e.arg v ∧ w = t := by
  rw [input,test_step,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,found,tail⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp found
    obtain ⟨same,parsed⟩ := test_step.mp tail
    cases agrees_iff.mp same
    obtain ⟨parsed,eq⟩ := pick_iff.mp parsed
    exact ⟨hit,ISO.parsed parsed,eq⟩
  · rintro ⟨hit,parsed,rfl⟩
    exact ⟨_,_,pick_iff.mpr ⟨hit,rfl⟩,
      test_step.mpr ⟨agrees_iff.mpr rfl,pick_iff.mpr ⟨parsed.run,rfl⟩⟩⟩

def perform (act : Action) (v : ISO.Reading) (b : Option ISO.Reading) : Code S Answers :=
  (pick (act.perform v b)).bind fun result => seq (ensure result.valid) (.done result)

theorem perform_iff {act : Action} : Runs sys (perform act v b) w out t ↔
    act.perform v b = some out ∧ out.valid = true ∧ w = t := by
  rw [perform,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,tail⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp got
    obtain ⟨valid,done⟩ := test_step.mp tail
    cases done
    exact ⟨hit,valid,rfl⟩
  · rintro ⟨hit,valid,rfl⟩
    exact ⟨_,_,pick_iff.mpr ⟨hit,rfl⟩,test_step.mpr ⟨valid,.done⟩⟩

end JsProof.Test262.TemporalTextComposition
