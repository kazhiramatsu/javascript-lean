import FlowClassicForDeepBindings
import FlowClassicForDeepRows
import Test262ClassicForDeep

/-!
The reader checks the binding layout, including mixed declarations.
The nine-level test certifies the generated text, child executions,
row count, width of every row and spelling of every digit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForDeepComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForDeep (Child Bound Row width rows appended line text finished)
open ForOf (Exit Scalar)
open Values (Text)
open ClassicForDeep (Cell initial Layout Mode probed hoisted)
variable {l : Layout} {strict : Bool} {s t : Cell} {v : Scalar}


open ClassicForLabel (lex)
open ClassicForDeep (shape Binary check)
variable {p : ClassicForDeep.Program} {src : String} {mode : Mode}

structure Printed (p : ClassicForDeep.Program) : Prop where
  run : Trace (evaluate (shape p.wide) []) [] (.normal (some (.text p.expected))) p.expected
  execution : Nested (shape p.wide) []
  count : (rows (shape p.wide) []).length = if p.wide then 16 else 1
  dimensions : ∀ r ∈ rows (shape p.wide) [], Binary r ∧ r.length = 9
  digits : ∀ r ∈ rows (shape p.wide) [],
    line r = (r.flatMap fun x => GeneratorMeta.ascii (toString x)) ++ [10]

theorem printed_iff : Printed p ↔ ClassicForDeep.Printed p := by
  have result : Trace (evaluate (shape p.wide) []) [] (.normal (some (.text p.expected))) p.expected ↔
      ClassicForDeep.evaluate (shape p.wide) [] [] = appended p.expected := by
    rw [Trace,trace_iff,evaluation _,Option.some.injEq];exact Iff.rfl
  exact ⟨fun h => ⟨result.mp h.run,nested_iff.mp h.execution,h.count,h.dimensions,h.digits⟩,
    fun h => ⟨result.mpr h.effect,nested_iff.mpr h.execution,h.count,h.dimensions,h.digits⟩⟩

theorem check_iff : check p = true ↔ Printed p := ClassicForDeep.check_iff.trans printed_iff.symm

def Pass (mode : Mode) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ ClassicForDeep.read mode ts = some p ∧
    BoundNames p.layout strict ∧ Printed p

theorem pass_iff : Pass mode strict src ↔ ClassicForDeep.Pass mode strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr names_iff printed_iff))

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : ClassicForDeep.read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass_iff.mpr (ClassicForDeep.pass_both bind comment tokens parsed ok strict)

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : ClassicForDeep.read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  pass_iff.mpr (ClassicForDeep.pass_sloppy bind comment tokens parsed ok)

theorem replay (ok : Pass mode strict src) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lex strict src ts ∧ ClassicForDeep.read mode ts = some p ∧ check p = true :=
  ClassicForDeep.replay (pass_iff.mp ok)

theorem no_strict_implicit (src) : ¬Pass .sloppy true src :=
  fun h => ClassicForDeep.no_strict_implicit src (pass_iff.mp h)

end JsProof.Test262.ClassicForDeepComposition
