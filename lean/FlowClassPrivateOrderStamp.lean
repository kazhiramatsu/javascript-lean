import FlowClassPrivateOrderAdopt

/-! A getter is allowed to install a private field after the reference
    has been built. The write must see the new slot on the old receiver. -/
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

theorem body_cut {α β : Type} {op : ProgramStep α} {out : α}
    {k : α → Classes.StampFlow.Task β} {u z} (ran : Runs machine op h out u)
    (rest : Run (k out) u z t) :
    Run ((Classes.StampFlow.body op).bind k) h z t :=
  Runs.bind_iff.mpr ⟨_,_,lifted.mpr ran,rest⟩

def put (a : Address) (v : Text) : Operation V :=
  next (write a (.primitive (.text v))) fun _ => .done (.normal (.primitive (.text v)))

def stamp (a : Address) (v : Text) : Classes.StampFlow.Task (Objects.Completion V) :=
  (Classes.StampFlow.body source).bind fun pair =>
  (Classes.StampFlow.body (resolve (some a))).bind fun
    | .normal ref =>
      (Classes.StampFlow.body (select pair)).bind fun _ =>
      (adopt v ref).bind fun _ => Classes.StampFlow.body (put ref v)
    | _ => .blocked "unresolved target in initialized method"

theorem put_field {old} (field : Classes.findSlot t a = some (.field old)) :
    Runs machine (put a v) t (.normal (.primitive (.text v)))
      (Classes.putSlot t a (.field (.text v))) := by
  have wrote : ClassPrivateOrder.write t a (.primitive (.text v)) =
      some (.normal (),Classes.putSlot t a (.field (.text v))) := by
    rw [ClassPrivateOrder.write,field]
    exact (CompoundPrivate.data_written (m := .data .undef) (d := .text v) field).1
  exact Runs.bind_iff.mpr ⟨_,_,(write_iff ..).mpr wrote,.done ..⟩

theorem allocated (h : World) :
    Runs machine source h ((accessor h).holder,(accessor h).getter) (accessor h).heap := by
  dsimp only [source,ClassPrivateFields.FieldFlow.allocate]
  rw [allocate_step,allocate_step]
  exact .done ..

theorem stamp_step (installed : Run (adopt v a) (accessor h).heap () t) :
    Run (stamp a v) h (.normal (.primitive (.text v))) (Classes.putSlot t a (.field (.text v))) := by
  have slot := (adopt_iff.mp installed).branded.1
  unfold stamp
  refine body_cut (allocated h) ?_
  refine body_cut ((resolve_iff (some a) (s := (accessor h).heap)).mpr rfl) ?_
  exact body_cut (selected h) (Runs.bind_iff.mpr ⟨_,_,installed,lifted.mpr (put_field slot)⟩)

theorem installed_late (entered : Enter (.stamp v) (some a) h) :
    ∃ u, Run (adopt v a) (accessor h).heap () u ∧
      Runs machine (write a (.primitive (.text v))) (accessor h).heap .typeError (accessor h).heap ∧
      Run (stamp a v) h (.normal (.primitive (.text v))) (Classes.putSlot u a (.field (.text v))) ∧
      extracted (.stamp v) (some a) h =
        some (.normal (.primitive (.text v)),Classes.putSlot u a (.field (.text v))) := by
  obtain ⟨_,installed⟩ := ready entered
  obtain ⟨before,result,_⟩ := getter_installs (adopt_iff.mp installed) entered.missing
  exact ⟨_,installed,(write_iff ..).mpr before,stamp_step installed,result⟩

theorem stamp_iff {out w} (entered : Enter (.stamp v) (some a) h) :
    Runs Classes.StampFlow.machine (stamp a v) (frame h) out w ↔
      ∃ u, Extracted (.stamp v) (some a) h (out,u) ∧ frame u = w := by
  obtain ⟨_,_,_,done,result⟩ := installed_late entered
  constructor
  · intro step
    obtain ⟨rfl,rfl⟩ := Runs.deterministic done step
    exact ⟨_,extracted_iff.mp result,rfl⟩
  · rintro ⟨_,observed,rfl⟩
    cases Option.some.inj (result.symm.trans (extracted_iff.mpr observed))
    exact done

end JsProof.Test262.ClassPrivateOrder.OrderFlow
