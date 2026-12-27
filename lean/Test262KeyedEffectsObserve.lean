import Test262KeyedEffectsDrive

/-!
Materialize the result on top of the final receiver and the protocol
objects. The spread checks a complete iterator visit. Mutated receiver,
observer order and counter witnesses use that same final execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Observation.store (obs : Observation) : KeyedTable.State :=
  let s := obs.base.store
  let t := {s with heap := {s.heap with nodes := obs.nodes}}
  t.save obs.base.receiver .set obs.final.live

def array (s : KeyedTable.State) (i : ObjectId) (vs : List Datum) : Option Unit := do
  let actual ← KeyedCombine.spread s i
  guard (decide (actual = vs.map Value.primitive))

def answer (s : KeyedTable.State) (v : V) : Expected → Option Unit
  | .bool b => guard (decide (v = flag b))
  | .array vs => do
    let .object i := v | none
    array s i vs

def Answered (s : KeyedTable.State) (v : V) : Expected → Prop
  | .bool b => v = flag b
  | .array vs => ∃ i, v = .object i ∧ KeyedCombine.Spread s i (vs.map Value.primitive)

def secondary (obs : Observation) (s : KeyedTable.State) : Check → Option Unit
  | .live vs => array s obs.base.receiver vs
  | .order es => guard (decide (obs.final.events = es))
  | .counts n m => guard (decide (obs.final.index = n ∧ obs.final.returns = m))

def Checked (obs : Observation) (s : KeyedTable.State) : Check → Prop
  | .live vs => KeyedCombine.Spread s obs.base.receiver (vs.map Value.primitive)
  | .order es => obs.final.events = es
  | .counts n m => obs.final.index = n ∧ obs.final.returns = m

def exercise (arg : Protocol) (x : Exercise) : Option Unit := do
  let obs ← drive arg x
  let (v,t) := KeyedCombine.make obs.store obs.answer
  answer t v x.expected
  secondary obs t x.second

def Observed (arg : Protocol) (x : Exercise) :=
  ∃ obs v t, Driven arg x obs ∧ KeyedCombine.make obs.store obs.answer = (v,t) ∧
    Answered t v x.expected ∧ Checked obs t x.second

variable {s : KeyedTable.State} {i : ObjectId} {v : V} {vs : List Datum}
  {obs : Observation} {x : Exercise} {expected : Expected} {test : Check} {arg : Protocol}

theorem actual_table (obs : Observation) :
    obs.store.table obs.base.receiver = some ⟨.set,obs.final.live⟩ := KeyedTable.saved _ _ _ _

theorem array_iff : array s i vs = some () ↔ KeyedCombine.Spread s i (vs.map Value.primitive) := by
  constructor
  · intro ok
    obtain ⟨_,spread,eq⟩ := unpack ok
    have yes := of_decide_eq_true (guarded eq)
    rw [yes] at spread
    exact KeyedCombine.spread_iff.mp spread
  · intro spread
    exact repack (KeyedCombine.spread_iff.mpr spread) (by rw [decide_eq_true rfl];rfl)

theorem answer_iff : answer s v expected = some () ↔ Answered s v expected := by
  cases expected with
  | bool b =>
    rw [Answered]
    constructor
    · intro ok;exact of_decide_eq_true (guarded ok)
    · intro eq;rw [answer,decide_eq_true eq];rfl
  | array vs =>
    constructor
    · intro ok
      cases v with
      | object i => exact ⟨i,rfl,array_iff.mp ok⟩
      | _ => cases ok
    · rintro ⟨_,rfl,spread⟩;exact array_iff.mpr spread

theorem secondary_iff : secondary obs s test = some () ↔ Checked obs s test := by
  cases test with
  | live _ => exact array_iff
  | order _ | counts _ _ =>
    rw [Checked]
    constructor
    · intro ok;exact of_decide_eq_true (guarded ok)
    · intro eq;rw [secondary,decide_eq_true eq];rfl

theorem exercise_sound (ok : exercise arg x = some ()) : Observed arg x := by
  obtain ⟨o,exec,ok⟩ := unpack ok
  dsimp only at ok
  obtain ⟨_,ans,more⟩ := unpack ok
  exact ⟨o,_,_,drive_sound exec,rfl,answer_iff.mp ans,secondary_iff.mp more⟩

theorem Observed.valid (ok : Observed arg x) :
    ∃ obs, Driven arg x obs ∧ Keyed.Valid obs.base.store.reg .set obs.final.live ∧
      obs.answer.good obs.base.store.reg := by
  obtain ⟨_,_,_,driven,_⟩ := ok
  exact ⟨_,driven,driven.valid⟩
end JsProof.Test262.KeyedEffects
