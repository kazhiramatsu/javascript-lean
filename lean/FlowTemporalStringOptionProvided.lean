import FlowTemporalStringOptionSamples

/-!
Allocate a fresh field bag at every callback, after callee resolution.
Future field accesses follow from the original input's prototype
hypotheses. The actual invocation also performs them on the precise
heap after options allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open TemporalStringOption (InputArg)
variable {req : Option InputArg}

def arguments (r : Realm) : Option InputArg → Code S (List V)
  | none => .done []
  | some .utc => .done [.primitive (.text (ascii "UTC"))]
  | some (.fields k n) =>
    (TemporalFields.build r (TemporalStringOption.record k n)).bind fun i => .done [.object i]

theorem arguments_iff (clean : Clear r w) (allowed : p.test.admits p.input.family) :
    Flow.Runs sys (arguments r p.test.literal) w actual t ↔
      Provided r w p.input.family p.test.literal actual t := by
  constructor
  · intro run
    cases test : p.test with
    | change field exp =>
      cases field with
      | utc => rw [test] at run; cases run; exact .utc
      | fields k n =>
        rw [test] at run allowed
        obtain ⟨_,_,head,done⟩ := Flow.Runs.bind_iff.mp run
        cases done
        have made := TemporalFields.build_iff.mp head
        obtain ⟨ext,held⟩ := TemporalFields.retained made
        exact .fields made held (fun _ more => TemporalTypes.access (held.preserved more)
          (clean.fields.preserved (World.append ext more)) allowed)
    | round | display | total | add | period | pair =>
      rw [test] at run; cases run; exact .none
  · intro ready
    generalize p.test.literal = req at ready ⊢
    cases ready with
    | utc | none => exact .done
    | fields made _ _ => exact Flow.Runs.bind_iff.mpr ⟨_,_,TemporalFields.build_iff.mpr made,.done⟩

theorem provided_frame (ok : Provided r w f req actual t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases ok with
  | utc | none => exact ⟨World.unchanged _,rfl⟩
  | fields item _ _ =>
    refine ⟨(TemporalFields.retained item).1,?_⟩
    obtain ⟨_,_,rfl⟩ := item
    rfl

def inspect (f : Family) : Option InputArg → List V → Code S Unit
  | none, [] => .done ()
  | some .utc, [_] => .done ()
  | some (.fields k n), [.object id] =>
    TemporalFields.proceed id (TemporalStringOption.record k n) (TemporalTypes.order true f)
  | _, _ => .blocked "missing Temporal argument"

theorem inspect_iff (ok : Provided r w f req actual t) (ext : t.extendsHeap v) :
    Flow.Runs sys (inspect f req actual) v () z ↔ v = z := by
  cases ok with
  | none | utc => exact (Flow.Runs.done_iff.trans (and_iff_right rfl))
  | fields _ _ all =>
    rw [inspect,TemporalFields.proceed_iff,and_iff_right (all _ ext)]

def operand (r : Realm) : Option Point → Code S Unit
  | none => .done ()
  | some b => TemporalDeltaComposition.copy r b

theorem operand_iff : Flow.Runs sys (operand r arg) w () t ↔ Operand r w arg t := by
  constructor
  · intro run
    cases arg with
    | none => cases run; exact .none
    | some b => exact .copy (TemporalDeltaComposition.copy_iff.mp run)
  · intro ok
    cases ok with
    | none => exact .done
    | copy made => exact TemporalDeltaComposition.copy_iff.mpr made

theorem operand_frame (ok : Operand r w arg t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases ok with
  | none => exact ⟨World.unchanged _,rfl⟩
  | copy made =>
    refine ⟨TemporalDeltaComposition.after_copy made,?_⟩
    obtain ⟨_,created,_⟩ := made
    exact (TemporalDeltaComposition.spawned created).2.2

end JsProof.Test262.TemporalStringOptionComposition
