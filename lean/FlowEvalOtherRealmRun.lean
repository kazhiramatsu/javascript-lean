import FlowEvalOtherRealmSetup

/-!
The initial miss, indirect declaration, unresolved caller typeof and
final foreign lookup are separate VM steps. The declaration grammar is
checked before the body executes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalOtherRealmComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root)
open EvalCellsComposition (readValue readValue_iff readValue_eq absent absent_eq
  publish publish_eq declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh initial entry programBody)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code : Text}
  {c : EvalResult.Completion} {callee : Nat} {p : EvalOtherRealm.Program}

open Objects.Compound
open EvalVisibility (inner)

def guardPlan (condition : Prop) [Decidable condition] : Code Realms Unit :=
  require condition (.done ())

theorem guard_iff {cond : Prop} [Decidable cond] :
    Trace (guardPlan cond) w () z ↔ cond ∧ w = z := by
  rw [guardPlan,Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff]
  exact and_congr_right fun _ => ⟨And.right,fun h => ⟨rfl,h⟩⟩

def missing (r : Realm) (x : String) : Code Realms Unit :=
  (atRealm r (absent top x)).bind fun b => guardPlan (b = true)

theorem missing_iff {r x} : Trace (missing r x) w () z ↔
    Env.Resolves (EvalCells.context x) (w.atRealm r).heap top (.normal none,(w.atRealm r).heap) ∧
      w = z := by
  have same : w.write r (w.atRealm r) = w := (lane r).put_read w
  rw [missing,bind_iff,← EvalCells.absent_iff]
  have hit : Trace (atRealm r (absent top x)) w (EvalCells.absent (w.atRealm r) top x) w := by
    rw [Trace,trace_iff,at_eq,absent_eq]
    exact congrArg (fun t => some (EvalCells.absent (w.atRealm r) top x,t)) same
  constructor
  · rintro ⟨b,m,got,rest⟩
    obtain ⟨rfl,rfl⟩ := unique hit got
    exact guard_iff.mp rest
  · exact fun ok => ⟨_,_,hit,guard_iff.mpr ok⟩

def inspect (p : EvalOtherRealm.Program) : Code Realms Unit :=
  (missing .home p.name).bind fun _ =>
  (guardPlan (p.callerType = ascii "undefined")).bind fun _ =>
  (.read fun w : Realms =>
    guardPlan (w.other.script.globals.own (key p.name) =
      some (.data (num p.literal) true true true)) : Code Realms Unit).bind fun _ =>
  (atRealm .other (readValue top root p.name)).bind fun v =>
    guardPlan (v = num p.property)

theorem lookup_iff {name v} :
    Trace (atRealm .other (readValue top root name)) w v z ↔
      EvalCells.readValue w.other top root name = some v ∧ w = z := by
  rw [at_iff,readValue_iff]
  constructor
  · rintro ⟨⟨ok,eq⟩,fixed⟩
    rw [← eq] at fixed
    exact ⟨ok,fixed⟩
  · exact fun ⟨ok,eq⟩ => by cases eq; exact ⟨⟨ok,rfl⟩,rfl⟩

theorem inspect_iff :
    Trace (inspect p) w () z ↔
      Env.Resolves (EvalCells.context p.name) w.home.heap top (.normal none,w.home.heap) ∧
      p.callerType = ascii "undefined" ∧
      w.other.script.globals.own (key p.name) = some (.data (num p.literal) true true true) ∧
      EvalCells.readValue w.other top root p.name = some (num p.property) ∧ w = z := by
  have atNode (w m : Realms) :
      Trace (.read fun w => guardPlan (w.other.script.globals.own (key p.name) =
        some (.data (num p.literal) true true true))) w () m ↔
        w.other.script.globals.own (key p.name) =
          some (.data (num p.literal) true true true) ∧ w = m := by
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff]
    exact guard_iff
  constructor
  · intro run
    obtain ⟨_,one,rest⟩ := then_iff.mp run
    obtain ⟨miss,rfl⟩ := missing_iff.mp one
    obtain ⟨_,two,rest⟩ := then_iff.mp rest
    obtain ⟨result,rfl⟩ := guard_iff.mp two
    obtain ⟨_,three,last⟩ := then_iff.mp rest
    obtain ⟨desc,rfl⟩ := (atNode ..).mp three
    obtain ⟨_,_,lookup,done⟩ := bind_iff.mp last
    obtain ⟨seen,rfl⟩ := lookup_iff.mp lookup
    obtain ⟨rfl,rfl⟩ := guard_iff.mp done
    exact ⟨miss,result,desc,seen,rfl⟩
  · rintro ⟨miss,result,desc,seen,rfl⟩
    exact then_iff.mpr ⟨_,missing_iff.mpr ⟨miss,rfl⟩,then_iff.mpr ⟨_,guard_iff.mpr ⟨result,rfl⟩,
      then_iff.mpr ⟨_,(atNode ..).mpr ⟨desc,rfl⟩,
        bind_iff.mpr ⟨_,_,lookup_iff.mpr ⟨seen,rfl⟩,guard_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

end JsProof.Test262.EvalOtherRealmComposition
