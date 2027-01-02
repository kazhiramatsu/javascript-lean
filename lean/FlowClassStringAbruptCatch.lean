import FlowClassStringAbruptCall

/-! The catch binding is local to the assertion. The surrounding frame
    receives the entire post-conversion heap when this scope is left. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAbrupt.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (Code)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap arguments arguments_iff)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (strings string_models)
open Values (Text)

def caught (p : Program) (msg : Text) : Code Unit :=
  .read fun z =>
    (expectTrue (decide (z.extra.read p.result = some .undef))).bind fun _ =>
      .write ((StringCast.Frame.mk z []).write p.binder (.primitive (.text msg))).heap <|
      .read fun localHeap =>
        (expectTrue (decide (localHeap.extra.read p.binder =
          some (.primitive (.text msg))))).bind fun _ =>
          (expectTrue (Harness.strict (.text msg) (.text p.expected))).bind fun _ =>
            .write z <| .read fun after =>
              expectTrue (decide (after.extra.read p.binder = none))

def Caught (p : Program) (msg : Text) (z : World) :=
  z.extra.read p.result = some .undef ∧
  ((StringCast.Frame.mk z []).write p.binder (.primitive (.text msg))).heap.extra.read
    p.binder = some (.primitive (.text msg)) ∧
  Harness.strict (.text msg) (.text p.expected) = true ∧ z.extra.read p.binder = none

theorem caught_iff {p msg h t} :
    Runs machine (caught p msg) h () t ↔ Caught p msg h ∧ t = h := by
  rw [caught,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,before,next⟩
    obtain ⟨a,rfl⟩ := (Confirms.test ..).run.mp before
    rw [Runs.write_iff,Runs.read_iff,Runs.bind_iff] at next
    obtain ⟨_,_,observe,next⟩ := next
    obtain ⟨b,rfl⟩ := (Confirms.test ..).run.mp observe
    obtain ⟨_,_,test,tail⟩ := Runs.bind_iff.mp next
    obtain ⟨c,rfl⟩ := (Confirms.test ..).run.mp test
    rw [Runs.write_iff,Runs.read_iff] at tail
    obtain ⟨d,rfl⟩ := (Confirms.test ..).run.mp tail
    exact ⟨⟨of_decide_eq_true a,of_decide_eq_true b,c,of_decide_eq_true d⟩,rfl⟩
  rintro ⟨⟨a,b,c,d⟩,rfl⟩
  refine ⟨(),_,(Confirms.test ..).run.mpr ⟨decide_eq_true a,rfl⟩,.write (.read ?_)⟩
  exact .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true b,rfl⟩)
    (.bind ((Confirms.test ..).run.mpr ⟨c,rfl⟩)
      (.write (.read ((Confirms.test ..).run.mpr ⟨decide_eq_true d,rfl⟩))))

def handler (p : Program) (out : Strings.Trace State) : Code Unit :=
  match out.result with
  | .throwValue (.primitive (.text msg)) => caught p msg
  | _ => .blocked "expected a thrown string"

theorem handler_iff {p out h t} :
    Runs machine (handler p out) h () t ↔
      ∃ msg, out.result = .throwValue (.primitive (.text msg)) ∧ Caught p msg h ∧ t = h := by
  constructor
  · intro ran
    unfold handler at ran
    split at ran
    next msg eq => exact ⟨msg,eq,caught_iff.mp ran⟩
    next => cases ran
  rintro ⟨msg,eq,ok⟩
  rw [handler,eq]
  exact caught_iff.mpr ok

end JsProof.Test262.StringAbrupt.AbruptFlow
