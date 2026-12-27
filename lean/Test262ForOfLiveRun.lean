import Test262ForOfLiveScan

/-!
Execute until exactly the certified number of visits and then require
a terminal pull. Any extra visit, early termination or failed assertion
is rejected. The number in the source is only an execution budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
def prepend (x : Sample) (o : List Sample × State) := (x::o.1,o.2)

/-- In this profile matching a Sample means SameValue for a single
primitive or object identity, or two such comparisons on pair fields.
All NaNs have a single encoding and the signs of zero remain distinct. -/
def run (body : Body) : Nat → State → Option (List Sample × State)
  | 0,s =>
    match pull s.data s.cursor with
    | .done => some ([],s)
    | _ => none
  | n+1,s =>
    match pull s.data s.cursor with
    | .done => none
    | .item x j =>
      if s.expected.current = some x then do
        let d ← edit s.data (body.edits s.expected.next)
        let rest ← run body n (s.resume j d)
        pure (prepend x rest)
      else none

theorem run_sound {b n s xs t} (got : run b n s = some (xs,t)) :
    Iterated b s xs t ∧ xs.length = n := by
  induction n generalizing s xs with
  | zero =>
    rw [run] at got
    cases h : pull s.data s.cursor with
    | done => rw [h] at got; cases got; exact ⟨.stop (pull_iff.mp h),rfl⟩
    | item => rw [h] at got; cases got
  | succ n ih =>
    rw [run] at got
    cases h : pull s.data s.cursor with
    | done => rw [h] at got; cases got
    | item x j =>
      rw [h] at got
      dsimp only at got
      split at got
      · rename_i ok
        obtain ⟨d,wrote,got⟩ := GeneratorMeta.unpack got
        obtain ⟨⟨ys,u⟩,remaining,got⟩ := GeneratorMeta.unpack got
        cases got
        obtain ⟨rest,len⟩ := ih remaining
        exact ⟨.more (pull_iff.mp h) ok (edited_iff.mp wrote) rest,congrArg Nat.succ len⟩
      · cases got

theorem Iterated.complete {b s xs t} (h : Iterated b s xs t) :
    run b xs.length s = some (xs,t) := by
  induction h with
  | stop last => rw [List.length_nil,run,pull_iff.mpr last]
  | more next ok wrote _ ih =>
    rw [List.length_cons,run,pull_iff.mpr next]
    dsimp only
    rw [ite_eq_left ok,edited_iff.mpr wrote]
    change (Option.bind (some _) _) = _
    rw [Option.bind_some]
    rw [ih]
    rfl

theorem run_iff {b n s xs t} : run b n s = some (xs,t) ↔ Iterated b s xs t ∧ xs.length = n := by
  constructor
  · exact run_sound
  · rintro ⟨h,rfl⟩; exact h.complete

structure Program where
  literal : Collection
  setup : List Edit
  expected : Goal
  body : Body
  count : Nat
  deriving Lean.ToExpr

def Program.start (p : Program) (c : Collection) : State := ⟨c,0,p.expected,0⟩

def execute (p : Program) : Option (List Sample × State) := do
  let c ← edit p.literal p.setup
  run p.body p.count (p.start c)

def History (p : Program) (xs : List Sample) (t : State) : Prop :=
  ∃ c, Edited p.literal p.setup c ∧ Iterated p.body (p.start c) xs t ∧ xs.length = p.count

theorem history_iff {p xs t} : execute p = some (xs,t) ↔ History p xs t := by
  constructor
  · intro h
    obtain ⟨c,setup,actual⟩ := GeneratorMeta.unpack h
    exact ⟨c,edited_iff.mp setup,run_iff.mp actual⟩
  · rintro ⟨c,setup,h⟩
    rw [execute,edited_iff.mpr setup]
    exact run_iff.mpr h

theorem History.deterministic {p xs ys t u} (h : History p xs t) (k : History p ys u) :
    xs = ys ∧ t = u := by
  have eq := (history_iff.mpr h).symm.trans (history_iff.mpr k)
  cases eq
  exact ⟨rfl,rfl⟩

theorem History.result {p xs t} (h : History p xs t) (valid : p.literal.Valid) :
    xs.length = p.count ∧ t.count = p.count ∧ t.data.Valid ∧ t.data.kind = p.literal.kind ∧
      Pull t.data t.cursor .done := by
  obtain ⟨_,setup,actual,len⟩ := h
  obtain ⟨ok,kind⟩ := setup.preserves valid
  obtain ⟨count,done,final,stop⟩ := actual.effects ok
  refine ⟨len,?_,done,final.trans kind,stop⟩
  change t.count = 0 + xs.length at count
  exact count.trans ((Nat.zero_add _).trans len)

end JsProof.Test262.ForOf.Live
