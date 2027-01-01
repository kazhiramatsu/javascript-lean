import FlowTypedSearchNaNTable

/-!
Nonempty scripts quantify over available mutable factories, float16
support, byte order and byte encodings. They keep the original lexer,
parser and strict-mode prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchNaNComposition
open Objects Flow.Linear TypedSearchNaN
open TypedArrays (Element)
open TypedArrayFamily (Features Visits Factory)
open ByteConversions (Column)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
open TypedColumnPlans (prepare prepared_iff)
open TypedSearchComposition (Env Ready execute execute_iff queries_iff unique)
variable {e : Element} {f : Factory} {le half : Bool} {flags : Features}
  {pick : Encoding} {log : History} {ys : Column} {env : Env}
  {b : Batch} {p : TypedSearchNaN.Program} {strict : Bool}


open TypedArrayVisits (each)

def program (flags : Features) (half le : Bool) (arg : Encoding × Env) :=
  Flow.Series.compile (run flags half le arg)

theorem append {q : TypedSearchNaN.Program} {arg : Encoding × Env} :
    Trace (program flags half le arg (p ++ q)) () () () ↔
      Trace (program flags half le arg p) () () () ∧
      Trace (program flags half le arg q) () () () := by
  rw [Trace,program,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),a,b⟩⟩

theorem sequence_iff :
    Sequence flags half le p ↔ ∀ b ∈ p, Factories b half le flags.factories := by
  constructor
  · intro all
    induction all with
    | done => exact fun _ h => nomatch h
    | next one _ ih =>
      intro b mem
      cases mem with
      | head => exact one
      | tail _ m => exact ih b m
  · intro all
    induction p with
    | nil => exact .done
    | cons b bs ih => exact .next (all _ (.head _)) (ih fun x h => all x (.tail _ h))

def Script (flags : Features) (half le : Bool) (p : TypedSearchNaN.Program) :=
  (∀ b ∈ p, ∀ f ∈ flags.factories, ∀ e ∈ roster b.floating half, needs b le f e) ∧
  ∀ arg, Trace (program flags half le arg p) () () ()

theorem script_iff : Script flags half le p ↔ Sequence flags half le p := by
  rw [sequence_iff]
  constructor
  · rintro ⟨safe,actions⟩ b m
    exact table_iff.mp ⟨safe b m,fun arg => run_iff.mp (each.mp (actions arg) b m)⟩
  · intro all
    exact ⟨fun b m => (table_iff.mpr (all b m)).1,
      fun arg => each.mpr fun b m => run_iff.mpr ((table_iff.mpr (all b m)).2 arg)⟩

def File (p : TypedSearchNaN.Program) : Prop :=
  p.isEmpty = false ∧ ∀ flags : Features, flags.immutable = false → ∀ half le,
    Script flags half le p

theorem file_iff : File p ↔ Passed p :=
  ⟨fun ⟨sites,all⟩ => ⟨TypedSearchComposition.nonempty.mp sites,
    fun f legal h l => script_iff.mp (all f legal h l)⟩,
   fun ok => ⟨TypedSearchComposition.nonempty.mpr ok.nonempty,
    fun f legal h l => script_iff.mpr (ok.all f legal h l)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedSearchNaN.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,file_iff.mpr (verified checked)⟩

end JsProof.Test262.TypedSearchNaNComposition
