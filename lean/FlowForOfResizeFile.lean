import FlowForOfResizeSuite
import Test262ForOfResize

/-!
Source acceptance requires the physical VM for every element kind and
both byte orders. Replay also preserves the optional Float16 branch
and the three subclass slots in the original harness order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)
open ForOf.Resize (check checkAt accepted Measured Confirmed constructors kinds)
variable {ps : ForOf.Resize.Program}

open ForOf.Resize (lex parse Family)
variable {strict : Bool} {source : String} {es : List Element}

def batch (ps : ForOf.Resize.Program) (le : Bool) (es : List Element) :=
  Flow.Series.compile (suite ps le) es

theorem batch_iff :
    Trace (batch ps le es) () () () ↔ ∀ e ∈ es, ∀ p ∈ ps, Trace (step p e) () () () := by
  induction es with
  | nil =>
    exact ⟨(fun _ _ mem => nomatch mem),fun _ => done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [batch,Flow.Series.compile,then_iff]
    constructor
    · rintro ⟨⟨⟩,tr,rest⟩ e mem
      cases mem with
      | head => exact suite_iff.mp tr
      | tail _ he => exact ih.mp rest e he
    · intro all
      exact ⟨(),suite_iff.mpr (all x (.head _)),ih.mpr (fun e he => all e (.tail _ he))⟩

def Observed (ps : ForOf.Resize.Program) :=
  ps ≠ [] ∧ ∀ le, Trace (batch ps le kinds) () () ()

theorem suite_verified : Observed ps ↔ ForOf.Resize.Verified ps := by
  apply and_congr Iff.rfl
  constructor
  · intro physical p mem e
    have ran := batch_iff.mp (physical false) e (ForOf.Resize.complete e) p mem
    exact (ForOf.Resize.checkAt_iff ..).mp ((step_iff ..).mp (Query.trace.mp ran))
  · intro verified le
    apply batch_iff.mpr
    intro e _ p member
    exact Query.trace.mpr ((step_iff ..).mpr ((ForOf.Resize.checkAt_iff ..).mpr
      (verified p member e)))

theorem observed_check (ps : ForOf.Resize.Program) :
    check ps = true ↔ Observed ps :=
  (ForOf.Resize.check_iff ps).trans suite_verified.symm

def Pass (strict : Bool) (source : String) :=
  ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ Observed ps

theorem pass_iff : Pass strict source ↔ ForOf.Resize.Pass strict source :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl suite_verified)

theorem pass_both {raw header body : String} {ts ps}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some ps)
    (ok : check ps = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,ps,lexedWith lex bind comment tokens strict,parsed,(observed_check ps).mp ok⟩

theorem replay (ok : Pass strict source) :
    ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ check ps = true ∧
      ∀ little float16, Trace (batch ps little (constructors float16)) () () () ∧
        Family ps little (constructors float16) := by
  obtain ⟨ts,ps,lexed,parsed,obs⟩ := ok
  have proven := suite_verified.mp obs
  refine ⟨ts,ps,lexed,parsed,(observed_check ps).mpr obs,?_⟩
  intro le flag
  exact ⟨batch_iff.mpr (fun e _ => batch_iff.mp (obs.2 le) e (ForOf.Resize.complete e)),
    ForOf.Resize.all_kinds proven _ _⟩

theorem checked (ok : Pass strict source) :
    ∃ ts ps, LexedWith lex strict source ts ∧ parse ts = some ps ∧ ps ≠ [] ∧
      ∀ p ∈ ps, ∀ e, ∃ r n, Trace (evaluate p e) () r () ∧ Trace (observe p r) () () () ∧
        Measured p e r n ∧ Execution (machine p e) [] (n+1) .undef (ForOf.Resize.start e) r := by
  obtain ⟨ts,ps,lexed,parsed,obs⟩ := ok
  exact ⟨ts,ps,lexed,parsed,obs.1,fun p hp e =>
    measured (batch_iff.mp (obs.2 false) e (ForOf.Resize.complete e) p hp)⟩

end JsProof.Test262.ForOfResizeComposition
