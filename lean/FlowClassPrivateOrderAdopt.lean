import FlowClassPrivateOrderGetter
import FlowClassStampConstruct

/-! The getter constructs C with its captured outer receiver. The stamp
    machine evaluates the base and derived layers. Restore the lexical
    environment, retaining the changes to the object and private slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
variable {v : Text}

def frame (h : World) : Classes.Stamp.World := {heap := h}

def Run {α : Type} (op : Classes.StampFlow.Task α) (h : World) (out : α) (t : World) :=
  Runs Classes.StampFlow.machine op (frame h) out (frame t)

theorem lifted {α : Type} {op : ProgramStep α} {out : α} :
    Run (Classes.StampFlow.body op) h out t ↔ Runs machine op h out t := by
  rw [Run,Classes.StampFlow.body_iff]
  constructor
  · rintro ⟨_,ran,same⟩
    cases same
    exact ran
  · exact fun ran => ⟨_,ran,rfl⟩

def adopt (v : Text) (a : Address) : Classes.StampFlow.Task Unit :=
  .read fun start =>
  .write (argument start.heap a) <|
  (Classes.StampFlow.construct (Subject.stamp v).classes request).bind fun
    | .normal id =>
      .read fun made =>
      .write {start with heap := restore start.heap made.heap} <|
      Classes.StampFlow.body <|
        both (expect id a.receiver) (witness fun t => Classes.findSlot t a = some (.field .undef))
    | _ => .blocked "failed derived construction"

theorem adopt_iff : Run (adopt v a) h () t ↔ Adopted v h a t := by
  rw [Run,adopt,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨out,w,constructed,last⟩
    cases out with
    | normal id =>
      rw [Runs.read_iff,Runs.write_iff] at last
      obtain ⟨⟨⟩,_,checked,more⟩ := Runs.bind_iff.mp (lifted.mp last)
      obtain ⟨rfl,rfl⟩ := expect_iff.mp checked
      obtain ⟨branded,rfl⟩ := (witness_iff _).mp more
      exact ⟨w,Classes.StampFlow.construct_iff.mp constructed,branded,rfl⟩
    | _ => cases last
  · rintro ⟨w,made,branded,rfl⟩
    exact ⟨_,_,Classes.StampFlow.construct_iff.mpr made,Runs.read_iff.mpr
      (Runs.write_iff.mpr (lifted.mpr (Runs.bind_iff.mpr
        ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,(witness_iff _).mpr ⟨branded,rfl⟩⟩)))⟩

/-- The modeled getter's unavailable-construction fallback cannot occur
    after setup. This calculation is independent of the stored text. -/
theorem ready (entered : Enter (.stamp v) (some a) h) :
    ∃ u, Run (adopt v a) (accessor h).heap () u := by
  let call := (Subject.stamp v).setup.bind fun
    | (some addr,world) => ClassPrivateOrder.adopt v (accessor world).heap addr
    | _ => none
  have live : call.isSome = true := by rfl
  unfold call at live
  rw [setup_iff.mpr entered] at live
  change (ClassPrivateOrder.adopt v (accessor h).heap a).isSome = true at live
  cases ran : ClassPrivateOrder.adopt v (accessor h).heap a with
  | none => rw [ran] at live;cases live
  | some u => exact ⟨u,adopt_iff.mpr (ClassPrivateOrder.adopt_iff.mp ran)⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow
