import FlowClassFieldCapture
import FlowClassDescriptorDefine
import ObjectClassFill

/-! Apply saved initializers to a selected receiver, in declaration
    order. The completed prefix and the throwing initializer determine
    the surviving heap, independently of the unexecuted suffix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.FieldSchedule
open Objects (Heap Key ObjectId)
open Objects.ClassDefinition (Eval Start Pending Field)
open Objects.Compound.Property (Hooks)
open ObjectEffect (Code next chain)
open Effect (Implements)

variable {S Q R A : Type} {sys : System (Heap S) Q R}
open Objects.ClassDefinition (Filled Interrupted)

abbrev Initializer (S Q R A : Type) := ObjectId → A → Code S Q R Objects.Value

def Initializes (sys : System (Heap S) Q R) (run : Initializer S Q R A) (start : Start S A) :=
  ∀ id expr, Implements sys (run id expr) (fun h => start h id expr)

def fill (run : Initializer S Q R A) (id : ObjectId) :
    List (Pending A) → Code S Q R Unit
  | [] => .done (.normal ())
  | p :: ps =>
    next (run id p.init) fun v =>
    next (DescriptorEffect.apply .object id p.name (.full (.fresh v))) fun _ =>
      fill run id ps

def stage (which : Bool) (run : Initializer S Q R A) (id : ObjectId)
    (ps : List (Pending A)) : Code S Q R Unit :=
  fill run id (ps.filter fun p => p.isStatic == which)

variable {start : Start S A} {run : Initializer S Q R A}
  {id : ObjectId} {h t w : Heap S} {ps : List (Pending A)} {err : Objects.Value}

theorem fill_iff (ok : Initializes sys run start) (id ps) :
    Implements sys (fill run id ps)
      (fun h => Objects.ClassDefinition.fill start id h ps) := by
  induction ps with
  | nil => exact Implements.done _
  | cons p ps ih =>
    simp only [fill,Objects.ClassDefinition.fill]
    apply chain (ok id p.init)
    intro v
    exact chain (DescriptorEffect.apply_iff .object id p.name (.full (.fresh v))) (fun _ => ih)

theorem stage_iff (ok : Initializes sys run start) (which id ps) :
    Implements sys (stage which run id ps)
      (fun h => Objects.ClassDefinition.stage which start id h ps) :=
  fill_iff ok id _

theorem filled (ok : Initializes sys run start) :
    Runs sys (fill run id ps) h (.normal ()) t ↔ Filled start id h ps t :=
  (fill_iff ok id ps).trans Objects.ClassDefinition.filled_iff

theorem interrupted (ok : Initializes sys run start) :
    Runs sys (fill run id ps) h (.throwValue err) t ↔ Interrupted start id err h ps t :=
  (fill_iff ok id ps).trans Objects.ClassDefinition.interrupted_iff

theorem append (ok : Initializes sys run start) {xs ys} :
    Runs sys (fill run id (xs ++ ys)) h (.normal ()) t ↔
      ∃ u, Runs sys (fill run id xs) h (.normal ()) u ∧
        Runs sys (fill run id ys) u (.normal ()) t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · exact fun r => ⟨h,.done,r⟩
    · rintro ⟨_,first,last⟩
      cases first
      exact last
  | cons p xs ih =>
    rw [List.cons_append,filled ok]
    constructor
    · intro runAll
      cases runAll with
      | cons init write rest =>
        obtain ⟨mid,left,right⟩ := ih.mp ((filled ok).mpr rest)
        exact ⟨mid,(filled ok).mpr (.cons init write ((filled ok).mp left)),right⟩
    · rintro ⟨mid,left,right⟩
      cases (filled ok).mp left with
      | cons init write rest =>
        exact .cons init write ((filled ok).mp
          (ih.mpr ⟨mid,(filled ok).mpr rest,right⟩))

theorem stop_after (ok : Initializes sys run start) {p : Pending A}
    (prior : Runs sys (fill run id ps) h (.normal ()) t)
    (fails : Runs sys (run id p.init) t (.throwValue err) w) (tail) :
    Runs sys (fill run id (ps ++ p :: tail)) h (.throwValue err) w :=
  (fill_iff ok ..).mpr
    (Objects.ClassDefinition.skip_tail ((filled ok).mp prior) ((ok id p.init).mp fails) tail)

end JsProof.Flow.FieldSchedule
