import FlowClassicForRun
import FlowLexicalMemoryCell
import Test262LexicalShadowRestore

/-!
Execute the body comparison through the current iteration cells. An
assertion failure still records the shadowed cell. The loop machine
clones both let cells before the first test and before the increment,
and preserves the const cells and the outer var counter in that form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalShadowComposition
open Flow.Linear
open GeneratorMeta (V key num)
open AnnexEvalComposition (Trace)
open ClassicForCells (Cell)
open ForOf.Lexical (Atom Answer)
open LexicalShadow (accepted visit entry saved updated global)
variable {plan : LexicalShadow.Plan} {c : Cell} {v : Atom}


def copy (p : LexicalShadow.Plan) : Code LexicalShadow.State (Except ForOf.Fault Unit) :=
  if p.fixed then .done (.ok ())
  else .read fun s =>
    (isolate s.x LexicalMemory.copy).bind fun x =>
      .write {s with x := x.2,counter := s.counter.copy} (.done (.ok ()))

def body (p : LexicalShadow.Plan) : Code LexicalShadow.State ForOf.Exit :=
  .read fun s =>
  (LexicalMemory.current s.x).bind fun x =>
  (LexicalMemory.current (p.y.enter p.fixed)).bind fun y =>
  .write (visit p s) (.done (if LexicalShadow.compare (some x) (some y) p.inside then
    .normal (some .undef) else .raised (.test none)))

def commands (p : LexicalShadow.Plan) : ClassicForComposition.Actions LexicalShadow.State where
  init := .done (.ok ())
  copy := copy p
  test := .read fun s =>
    .done (.ok (.primitive (.flag ((Values.Number.ofNat s.counter.index).lt (.ofNat 1)))))
  body := body p
  increment := .read fun s => .write {s with counter := s.counter.bump 0} (.done (.ok ()))

theorem copy_eq (p : LexicalShadow.Plan) (s : LexicalShadow.State) :
    effect (copy p) s = some (.ok (),LexicalShadow.copy p s) := by
  rw [copy,LexicalShadow.copy]
  cases p.fixed
  · rw [ite_eq_right Bool.false_ne_true,effect,sequence,isolate_eq,store_effect,
      LexicalMemory.copy_eq]; rfl
  · rfl

theorem body_eq (p : LexicalShadow.Plan) (s : LexicalShadow.State) :
    effect (body p) s = some (LexicalShadow.runBody p s) := by
  rw [body,effect,sequence,LexicalMemory.current_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,LexicalMemory.current_eq,LexicalShadow.runBody,LexicalShadow.test,
    LexicalShadow.current,LexicalShadow.current]; rfl

theorem models (p : LexicalShadow.Plan) :
    ClassicForComposition.Models (commands p) (LexicalShadow.loop p) :=
  ⟨fun _ => rfl,copy_eq p,fun _ => rfl,body_eq p,fun _ => rfl⟩

def Reads (c : Cell) (v : Atom) :=
  Trace (LexicalMemory.load c.env) c.memory (.normal v) c.memory

def Leaves (c : Cell) (v : Atom) :=
  Trace (LexicalMemory.leave c) c.memory (.normal v) c.memory

theorem reads_iff : Reads c v ↔ LexicalShadow.read c = some (.normal v) :=
  LexicalMemory.load_iff.trans (and_iff_left rfl)

theorem leaves_iff : Leaves c v ↔ c.leave = some (.normal v) :=
  LexicalMemory.leave_iff

theorem last_iff {old : Option Cell} :
    (∃ c, old = some c ∧ Leaves c v) ↔ old.bind Cell.leave = some (.normal v) := by
  cases old with
  | none => exact ⟨fun ⟨_,h,_⟩ => (nomatch h),fun h => nomatch h⟩
  | some c =>
    constructor
    · rintro ⟨d,eq,left⟩; cases eq; exact leaves_iff.mp left
    · exact fun h => ⟨c,rfl,leaves_iff.mpr h⟩

structure Finished (p : LexicalShadow.Plan) : Prop where
  loopRun : ClassicForComposition.Execution (commands p) [] 2 (LexicalShadow.start p)
    ⟨.test,.normal (some .undef),updated p⟩
  bodyX : Reads (entry p).x p.inside.first
  bodyY : Reads (p.y.enter p.fixed) p.inside.second
  afterX : Leaves (updated p).x p.outside.first
  afterY : ∃ c, (updated p).retired = some c ∧ Leaves c p.outside.second
  write : Trace (LexicalMemory.write (num 1))
    (LexicalShadow.copy p (saved p)).counter.cell () (updated p).counter.cell
  counter : (global p (updated p)).own (key "i") =
      (if p.fixed then some (.data (num 1) true true false) else none)
  globalX : (global p (updated p)).own (key "x") = none
  globalY : (global p (updated p)).own (key "y") = none

theorem finished_iff : Finished plan ↔ LexicalShadow.Finished plan := by
  constructor
  · intro h
    exact ⟨(ClassicForComposition.execution_iff (models _)).mp h.loopRun,
      reads_iff.mp h.bodyX,reads_iff.mp h.bodyY,leaves_iff.mp h.afterX,last_iff.mp h.afterY,
      LexicalMemory.written.mp h.write,h.counter,h.globalX,h.globalY⟩
  · intro h
    exact ⟨(ClassicForComposition.execution_iff (models _)).mpr h.loopRun,
      reads_iff.mpr h.bodyX,reads_iff.mpr h.bodyY,leaves_iff.mpr h.afterX,last_iff.mpr h.afterY,
      LexicalMemory.written.mpr h.write,h.counter,h.globalX,h.globalY⟩

end JsProof.Test262.LexicalShadowComposition
