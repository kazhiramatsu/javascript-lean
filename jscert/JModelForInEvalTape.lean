import JModelForInVisit
import Test262ForInEval
import FlowSeries

/-!
Replay the emitted keys against the eval binding. Separately, search
the resulting string in program order. The short-circuit and bitwise
forms have different failure traces even when their booleans agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInEvalTape
open Test262 Test262.ForInEval
open Flow.Linear (Code effect)
open Values (Text)
open AsyncMachine (Ends)

def assign (k : Text) : Code Cells Unit := .read fun s => .write (s.write k) (.done ())

abbrev replayKeys := Flow.Series.compile assign

theorem replay {ctx endCtx : Cells} {ks : List Text} :
    Ends (replayKeys ks) ctx () endCtx ↔ writes ctx ks = endCtx := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff]
  have eq (cx : Cells) (keys : List Text) :
      effect (replayKeys keys) cx = some ((),writes cx keys) := by
    induction keys generalizing cx with
    | nil => rfl
    | cons k ks ih =>
      rw [replayKeys,Flow.Series.compile,Flow.Linear.sequence,assign,effect,effect,effect]
      exact ih _
  rw [eq,Option.some.injEq,Prod.mk.injEq]
  exact ⟨And.right,fun e => ⟨rfl,e⟩⟩

def find (q : Text) : Code Text Bool := .read fun s => .done (found s q)

def searches (mode : Join) : List Text → Code Text (Bool × List Text)
  | [] => .done (true,[])
  | q::qs => (find q).bind fun hit =>
    match mode with
    | .short => if hit then
        (searches mode qs).bind fun r => .done (r.1,q::r.2)
      else .done (false,[q])
    | .bitAnd => (searches mode qs).bind fun r => .done (both hit r.1,q::r.2)

theorem effect_eq (mode : Join) (qs : List Text) (s : Text) :
    effect (searches mode qs) s = some (series mode s qs,s) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [searches,Flow.Linear.sequence,find,effect,effect,ForInEval.series.eq_def]
    dsimp only [Bind.bind,Option.bind]
    cases mode with
    | short =>
      cases found s q with
      | false => rfl
      | true =>
        dsimp only
        rw [ite_eq_left (Eq.refl true),Flow.Linear.sequence,ih]
        rfl
    | bitAnd =>
      dsimp only
      rw [Flow.Linear.sequence,ih]
      rfl

theorem queries {mode : Join} {qs : List Text} {s : Text} :
    Ends (searches mode qs) s (true,qs) s ↔
    ∀ q ∈ qs, ∃ i, Objects.Strings.Occurrence.At s q i := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq,Option.some.injEq,
    Prod.mk.injEq,← success (mode := mode)]
  constructor
  · intro yes
    rw [yes.1]
  · intro all
    exact ⟨Prod.ext all (all_calls all),rfl⟩

end JsProof.JSCert.Registered.ForInEvalTape
