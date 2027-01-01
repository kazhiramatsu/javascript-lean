import FlowClassValueInitialize

/-! Methods and static fields precede optional construction.
    The declaration returns the complete state and publishes the
    same heap to the caller for subsequent expression evaluation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)
open ClassStatic.StaticFlow (blank blank_effect)
open ClassDefault.DefaultFlow (constructBase base_effect)

def make (p : Program) : Code Unit :=
  if !p.construct then .done ()
  else .read fun s =>
    (heap.embed (constructBase .empty [] s.cls.ctor)).bind fun id =>
    .read fun t => .write {t with instanceId := some id}
      (Flow.Series.compile member (p.fields false))

theorem make_effect (p s) :
    effect (make p) s = (p.make s).map receipt := by
  rw [make,Program.make]
  cases p.construct with
  | false => rfl
  | true =>
    have no : (!true) ≠ true := by decide
    rw [ite_eq_right no,ite_eq_right no,effect]
    rw [sequence,Cell.embedded,base_effect]
    dsimp only [heap]
    cases ClassDefault.base .empty s.heap [] s.cls.ctor with
    | none => rfl
    | some pair => exact members ..

def initializerPlan (p : Program) : Code Unit :=
  (Flow.Series.compile member p.methods).bind fun _ =>
  (Flow.Series.compile member (p.fields true)).bind fun _ =>
  make p

theorem init_effect (p s) :
    effect (initializerPlan p) s = (do
      let t ← install s p.methods
      let u ← install t (p.fields true)
      p.make u).map receipt := by
  rw [initializerPlan,sequence,members]
  cases install s p.methods with
  | none => rfl
  | some t =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,receipt]
    rw [sequence,members]
    cases install t (p.fields true) with
    | none => rfl
    | some u => exact make_effect p u

def prepare (p : Program) : Flow.Linear.Code World State :=
  (blank "C").bind fun cls =>
  .read fun h =>
  (isolate ⟨cls,h,none,[],[]⟩ (initializerPlan p)).bind fun result =>
  .write result.2.heap (.done result.2)

theorem prepared (p) : effect (prepare p) ObjectBox.initial =
    p.prepare.map fun s => (s,s.heap) := by
  rw [prepare,sequence,blank_effect,Program.prepare]
  cases ClassStatic.blank ObjectBox.initial "C" with
  | none => rfl
  | some pair =>
    rcases pair with ⟨cls,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    rw [sequence,isolate_eq,init_effect]
    cases install ⟨cls,h,none,[],[]⟩ p.methods with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases install t (p.fields true) with
      | none => rfl
      | some u =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases p.make u <;> rfl

theorem prepared_iff {p s h} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (prepare p) ObjectBox.initial)
      (Flow.VM.start (.done s) h) ↔ Prepared p s ∧ h = s.heap := by
  rw [Flow.Linear.trace_iff,prepared,← ClassFieldValue.prepare_iff]
  cases p.prepare with
  | none => exact ⟨(fun impossible => nomatch impossible),fun ⟨bad,_⟩ => nomatch bad⟩
  | some t =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; rfl

end JsProof.Test262.ClassFieldValue.ValueFlow
