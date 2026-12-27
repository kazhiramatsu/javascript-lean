import Test262AsyncPromiseOrderLaunch

/-!
Compare the execution with a second definition selecting the first successful proposal in arrival order. Arrays and AggregateError contents are subsequently read by input position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open Async (Outcome bind_some)
open PromiseMethod (Pair World)

def allResults (xs : Rows) (rejected : Bool) : Bool :=
  xs.all fun x => x.2.isRejection == rejected

def propose (g : Group) (prior : Rows) (r : Outcome) : Option Outcome :=
  let final := prior.length + 1 == g.count
  match g.op,r with
  | .race,_ | .all,.rejected _ | .any,.fulfilled _ => some r
  | .all,.fulfilled _ =>
    if final && allResults prior false then some (.fulfilled g.value) else none
  | .allSettled,_ =>
    if final then some (.fulfilled g.value) else none
  | .any,.rejected _ =>
    if final && allResults prior true then some (.rejected g.value) else none

def element (s : State) (cap : Pair) (g : Group) (index : Nat) (r : Outcome) :
    Option World := do
  guard (index < g.count && (PromiseMethod.lookup index (s.rows g)).isNone)
  let w ← complete g s.world (propose g (s.rows g) r)
  w.attempt cap Async.unitResult

def first : Rows → Option Bool → Option Outcome
  | [],_ => none
  | (_,r)::_,none => some r
  | (_,r)::rest,some rejected =>
    if r.isRejection == rejected then some r else first rest (some rejected)

def expected (g : Group) (xs : Rows) : Option Outcome :=
  let all := xs.length == g.count
  match g.op with
  | .race => first xs none
  | .all => first xs (some true) <|> (if all then some (.fulfilled g.value) else none)
  | .any => first xs (some false) <|> (if all then some (.rejected g.value) else none)
  | .allSettled => if all then some (.fulfilled g.value) else none

def agrees (s : State) (g : Group) : Bool :=
  match s.world.tasks.lookup g.cap.dest,expected g (s.rows g) with
  | some (.settled actual),some answer => actual == answer
  | _,_ => false

theorem element_at {s : State} {cap : Pair} {g : Group} {index : Nat} {r : Outcome} {w : World}
    (ok : element s cap g index r = some w) :
    index < g.count ∧ PromiseMethod.lookup index (s.rows g) = none ∧
      ∃ t, complete g s.world (propose g (s.rows g) r) = some t ∧
            t.attempt cap Async.unitResult = some w := by
  unfold element at ok
  obtain ⟨valid,h⟩ := AsyncPromiseIter.guardSome ok
  obtain ⟨i,absent⟩ := Bool.and_eq_true_iff.mp valid
  refine ⟨of_decide_eq_true i,?_,bind_some h⟩
  cases item : PromiseMethod.lookup index (s.rows g) with
  | none => rfl
  | some _ => rw [item] at absent; cases absent

theorem race_first (g : Group) (i : Nat) (r : Outcome) (xs : Rows) (op : g.op = .race) :
    expected g ((i,r)::xs) = some r := by
  rw [expected,op]
  rfl

theorem already_won (g : Group) (w : World) (used : w.claimed.contains g.cap.token = true)
    (answer : Option Outcome) : complete g w answer = some w := by
  cases answer with
  | none => rfl
  | some r => exact PromiseMethod.ignored used r

theorem agrees_iff (s : State) (g : Group) : agrees s g = true ↔
    ∃ answer, expected g (s.rows g) = some answer ∧
      s.world.tasks.lookup g.cap.dest = some (.settled answer) := by
  unfold agrees
  cases a : s.world.tasks.lookup g.cap.dest with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,_,h⟩; cases h
  | some p =>
    cases p with
    | pending _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_,_,h⟩; cases h
    | settled r =>
      cases b : expected g (s.rows g) with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_,h,_⟩; cases h
      | some answer =>
        constructor
        · intro h
          have same : r = answer := beq_iff_eq.mp h
          exact ⟨answer,rfl,by rw [same]⟩
        · rintro ⟨_,eq,h⟩; cases eq; cases h; exact beq_iff_eq.mpr rfl

end JsProof.Test262.AsyncPromiseOrder
