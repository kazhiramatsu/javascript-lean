import Test262JSONForwardAppendCall
import Test262JSONOriginLinks
import Test262JSONLive

/-! Execute independent source blocks in a single initialized realm.
The fresh arrays used for private logs are observable only by their
dense entries. The parsed graph retains every write across calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardAppend
open Objects
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONOrigin (Captured Complete Linked)

def one (q : Query) (live : Store) : Option Store := do
  let (root,h) ← JSONLive.parse live q.source
  let f ← JSONOrigin.capture h root q.source
  let (.normal _,s) ← Reviver.start (world q h) 64 f.edition 0
    (JSONReviver.initial h []) root | none
  guard (decide (s.extra = q.expected))
  return ⟨s.nodes,()⟩

def Ran (q : Query) (live next : Store) :=
  ∃ root h f v s,
    JSONGrammar.Valid q.source ∧ JSONAmbient.Actual live q.source root h ∧
    Captured h root q.source f ∧ Complete h f.rows ∧ Linked h f.rows f.root ∧
    Reviver.Starts (world q h) 64 f.edition 0 (JSONReviver.initial h [])
      root (.normal v,s) ∧
    Observations q h ∧ next.nodes = s.nodes ∧ s.extra = q.expected

theorem ran {q live next} (ok : one q live = some next) : Ran q live next := by
  unfold one at ok
  obtain ⟨⟨root,h⟩,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨f,recorded,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,s⟩,steps,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | throwValue | typeError => cases ok
  | normal v =>
    obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
    cases ok
    obtain ⟨grammar,actual⟩ := JSONLive.parsed parsed
    have rows := JSONOrigin.captured recorded
    obtain ⟨ready,linked⟩ := rows.complete
    exact ⟨_,_,f,v,s,grammar,actual,rows,ready,linked,Reviver.start_iff.mp steps,
      observations _ _,rfl,of_decide_eq_true (acceptedGuard same)⟩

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

end JsProof.Test262.JSONForwardAppend
