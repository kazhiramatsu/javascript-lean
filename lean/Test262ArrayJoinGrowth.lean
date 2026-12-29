import Test262ArrayJoinGrowthRead
import Test262ArrayJoinGrowthFlow
import Test262TypedJoinGrowth

/-!
Programs with two independent fresh-buffer loops. Check decimal widths and
separator text. Admission assumes successful allocation and requested resize
of these small buffers. The numeric answers cover both content families.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed)
open TypedJoin (fold)
open TypedJoinGrowth (Case Shape)
open TypedJoinDetach (initial changed source)
open Resizable (Block)
open TypedArrayResize (format)

open TypedJoinGrowth (original writes fits indexed measurable count)

def check (c : Case) := decide (c.shape.maximum ≤ 10) && TypedJoinGrowth.check c

def Completed (c : Case) (e : Element) (le : Bool) (b : Block) :=
  let w := c.shape.before e
  let a := c.shape.post e le b
  Indexed a.record le b.data (c.shape.column (format e).big) ∧
  a.record.length = c.shape.region.length c.shape.target ∧
  Executed w a c.separator c.expected c.shape.size

structure Runs (c : Case) (e : Element) (le : Bool) : Prop where
  small : c.shape.maximum ≤ 10
  admissible : c.shape.well
  width : TypedGetter.Width e
  aligned : (c.shape.region.view e).offset % e.bytes = 0 ∧
    (c.shape.region.view e).Fits (c.shape.size*e.bytes)
  count : (c.shape.before e).length = some c.shape.size
  start : TypedJoinDetach.initial.extra = 0
  converted : Conversion.Exotic.Converts (TypedJoinDetach.coercion c.separator)
    Symbols.Constant.toPrimitive.id TypedJoinDetach.initial (some .string) TypedJoinDetach.source
    (.normal (.primitive (.text c.separator)),TypedJoinDetach.changed)
  finish : TypedJoinDetach.changed.extra = 1
  changed : ∃ b, Resizable.Resize 0 (c.shape.block e) (c.shape.target*e.bytes) true (true,b)
  precise : ∀ b, Resizable.Resize 0 (c.shape.block e) (c.shape.target*e.bytes) true (true,b) →
    Completed c e le b

theorem run {c : Case} (ok : check c = true) (e : Element) (le : Bool) :
    Runs c e le := by
  obtain ⟨limit,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,answers⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨size,sep⟩ := Bool.and_eq_true_iff.mp bounds
  have well := of_decide_eq_true size
  refine ⟨of_decide_eq_true limit,well,TypedGetter.width e,IteratorResize.construct (fits c.shape) e,
    original _ _,rfl,TypedJoinDetach.single _,rfl,writes well e,?_⟩
  intro b step
  have hit := indexed (le:=le) well step
  refine ⟨hit,measurable _ step.copied.2.2.1,
    executed (a:=c.shape.post e le b) rfl rfl rfl (original _ _) well.2.2 ?_ sep hit ?_⟩
  · exact count _ _ _ _
  · cases (format e).big
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp answers).1
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp answers).2

def verify (p : Program) := check p.fixed && check p.tracking

def All (c : Case) := ∀ le enabled,
  TypedArrayFamily.Visits (fun e => Runs c e le) (ForOf.Resize.constructors enabled)

def Passed (p : Program) := All p.fixed ∧ All p.tracking

theorem all_runs {c : Case} (ok : check c = true) : All c :=
  fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => run ok e le)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨all_runs (Bool.and_eq_true_iff.mp ok).1,all_runs (Bool.and_eq_true_iff.mp ok).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.ArrayJoinGrowth
