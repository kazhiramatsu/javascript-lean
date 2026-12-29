import Test262JSONSourceClaim
import Test262JSONLive

/-! A closed sequence of calls with one context checker per call.
Keep the returned graph and all prior allocations across calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONSourceContainer
open Objects
open Values (Text)
open GeneratorMeta (Store V)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONSourceClaim (Claim holds Follows Saw)
open JSONOrigin (Captured Complete Linked)
open JSONContext (State Sources world)

structure Query where
  source : Text
  expected : Sources
  checks : List Claim
  deriving Repr, Lean.ToExpr

abbrev Program := List Query

def one (q : Query) (live : Store) : Option Store := do
  let (root,h) ← JSONLive.parse live q.source
  let f ← JSONOrigin.capture h root q.source
  let (.normal v,s) ← Reviver.start (world q.expected h) 64 f.edition 0
    (JSONReviver.initial h 0) root | none
  guard (decide (v = root))
  guard (q.checks.all (holds s v))
  return ⟨s.nodes,()⟩

def Ran (q : Query) (live next : Store) :=
  ∃ root h f s,
    JSONGrammar.Valid q.source ∧ JSONAmbient.Actual live q.source root h ∧
    Captured h root q.source f ∧ Complete h f.rows ∧ Linked h f.rows f.root ∧
    Reviver.Starts (world q.expected h) 64 f.edition 0 (JSONReviver.initial h 0)
      root (.normal root,s) ∧
    JSONContext.Checked q.expected h ∧ next.nodes = s.nodes ∧
      ∀ test ∈ q.checks, ∃ v, Follows s root test.path v ∧ Saw s v test.want

theorem ran {q live next} (ok : one q live = some next) : Ran q live next := by
  unfold one at ok
  obtain ⟨⟨root,h⟩,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨f,recorded,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,s⟩,steps,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | throwValue | typeError => cases ok
  | normal v =>
    obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,yes,ok⟩ := bind_some_iff.mp ok
    cases ok
    have eq : v = root := of_decide_eq_true (acceptedGuard same)
    subst v
    obtain ⟨grammar,actual⟩ := JSONLive.parsed parsed
    have rows := JSONOrigin.captured recorded
    obtain ⟨ready,linked⟩ := rows.complete
    exact ⟨_,_,f,s,grammar,actual,rows,ready,linked,Reviver.start_iff.mp steps,
      JSONContext.checked _ _,rfl,fun c mem =>
        JSONSourceClaim.read_claim ((Values.checked_all _ _).mp (acceptedGuard yes) c mem)⟩

def run : Store → Program → Bool
  | _,[] => true
  | h,q::tail => (one q h).any fun t => run t tail

inductive Sequence : Store → Program → Prop where
  | nil : Sequence h []
  | cons : Ran q h t → Sequence t tail → Sequence h (q::tail)

theorem executed {live p} (ok : run live p = true) : Sequence live p := by
  induction p generalizing live with
  | nil => exact .nil
  | cons q tail ih =>
    rw [run] at ok
    cases first : one q live with
    | none => rw [first] at ok; cases ok
    | some next =>
      rw [first] at ok
      exact .cons (ran first) (ih ok)

def check (p : Program) := run ModuleJSON.Data.initial p
def Verified (p : Program) := Sequence ModuleJSON.Data.initial p

theorem verified {p} (ok : check p = true) : Verified p := executed ok

end JsProof.Test262.JSONSourceContainer
