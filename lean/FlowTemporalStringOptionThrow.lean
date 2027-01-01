import FlowTemporalStringOptionConvert

/-!
The conversion completion drives the actual exception. A Symbol fails
inside ToString. A returned string must first fail the permitted values
check before a RangeError can be thrown. Neither path has suffix reads.
Observe the thrown object's inherited constructor before checking the
expected class.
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

open TemporalInvalidComposition (catchRange catch_iff)
variable {completion : Objects.Completion Text} {err : CoerceOption.Error}

theorem origin (ok : Opened strict r p a arg i args s w j x z) :
    rebase s x = s.value := by
  obtain ⟨_,_,_,_,given,_⟩ := ok
  exact rebase_value given

def raise (p : TemporalStringOption.Program) : Objects.Completion Text → Code S CoerceOption.Error
  | .typeError => .done .type
  | .normal x =>
    seq (ensure (decide (Options.read (decide (p.plan.kind = .display)) x p.bag.field =
      .outOfRange))) (.done .range)
  | .throwValue .. => .blocked "unexpected option throw"

theorem raise_iff :
    Flow.Runs sys (raise p completion) w err t ↔
      Stops (decide (p.plan.kind = .display)) p.bag.field completion err ∧ w = t := by
  constructor
  · intro run
    cases completion with
    | typeError => cases run; exact ⟨.symbol,rfl⟩
    | throwValue => cases run
    | normal text =>
      obtain ⟨bad,done⟩ := test_step.mp run
      cases done
      exact ⟨.bad (of_decide_eq_true bad),rfl⟩
  · rintro ⟨stop,rfl⟩
    cases stop with
    | symbol => exact .done
    | bad h => exact test_step.mpr ⟨decide_eq_true h,.done⟩

def handle (r : Realm) (e : TypeErrorInfo) (p : TemporalStringOption.Program)
    (err : CoerceOption.Error) (completion : Objects.Completion Text) : Code S Unit :=
  (raise p completion).bind fun actual =>
    seq (catchRange (TemporalTypes.errors r e (exception actual))) (ensure (decide (actual = err)))

theorem handle_iff : Flow.Runs sys (handle r e p err completion) w () t ↔
    Stops (decide (p.plan.kind = .display)) p.bag.field completion err ∧
    TemporalTypes.Caught r e w t (exception err) := by
  rw [handle,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨bad,rfl⟩ := raise_iff.mp first
    obtain ⟨_,caught,compare⟩ := seq_iff.mp tail
    obtain ⟨same,rfl⟩ := ensure_iff.mp compare
    cases of_decide_eq_true same
    exact ⟨bad,catch_iff.mp caught⟩
  · rintro ⟨bad,caught⟩
    exact ⟨_,_,raise_iff.mpr ⟨bad,rfl⟩,seq_iff.mpr
      ⟨_,catch_iff.mpr caught,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

def trial (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalStringOption.Program)
    (a : Point) (arg : Option Point) (i : ObjectId) (args : List V) (s : Sample) : Code S Unit :=
  (entry strict r p a arg i args s).bind fun (j,x) =>
    (convert p s j x).bind fun result => handle r e p (fault s) result.1

theorem trial_iff (clean : Clear r w) (ctx : Bound r w p a arg i args)
    (ok : Strings.allowed p.reply = true) :
    Flow.Runs sys (trial strict r e p a arg i args s) w () z ↔
      Throws strict r e p a arg i args s w z := by
  rw [trial,continue_iff (next := fun j x => (convert p s j x).bind
    fun result => handle r e p (fault s) result.1) (R := fun v z => Failed p.plan p.bag p.reply s ∧
    TemporalTypes.Caught r e v z (exception (fault s))) clean ctx]
  · exact ⟨fun h => ⟨h⟩,fun h => h.body⟩
  · intro v j x source vis
    rw [convert_iff ok (origin source) vis,handle_iff]
    exact ⟨fun ⟨pre,events,bad,caught⟩ => ⟨⟨pre,events,bad⟩,caught⟩,
      fun ⟨h,caught⟩ => ⟨h.prefixReads,h.observed,h.abrupt,caught⟩⟩

end JsProof.Test262.TemporalStringOptionComposition
