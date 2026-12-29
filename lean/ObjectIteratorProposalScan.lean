import ObjectIteratorProposalOpen
import ObjectArraySearchProbe

/-! Step-by-step demand for iterator-includes and iterator-chunking.
A scan stops at one observable boundary. Its unbounded relation has no
fuel parameter. Exhausted fuel never denotes a JS result. Each move
uses IteratorStepValue, including steps discarded before comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.Iteration.Proposal
open Assignment.Closing (Hooks close Closed close_iff)

inductive Grouping where
  | disjoint
  | sliding (allowShort : Bool)
  deriving Repr, Lean.ToExpr

inductive Cursor where
  | finding (item : Value) (skip : Guard.Limit)
  | grouping (kind : Grouping) (width : Nat) (buffer : List Value)
  deriving Repr, Lean.ToExpr

def beginAt : Plan → Cursor
  | .search v n => .finding v n
  | .chunks n => .grouping .disjoint n []
  | .windows n b => .grouping (.sliding b) n []

inductive Notice where
  | endOfInput
  | found
  | yieldArray (items : List Value) (resumeAt : Option Cursor)
  deriving Repr

inductive Action where
  | stop (c : Completion Notice)
  | closeMatch
  | more (next : Cursor)

def atEnd : Cursor → Notice
  | .finding _ _ => .endOfInput
  | .grouping _ _ [] => .endOfInput
  | .grouping .disjoint _ (x::xs) => .yieldArray (x::xs) none
  | .grouping (.sliding short) n (x::xs) =>
    if short && (x::xs).length < n then .yieldArray (x::xs) none else .endOfInput

def insert (kind : Grouping) (n : Nat) (buffer : List Value) (v : Value) :=
  match kind with
  | .disjoint => buffer ++ [v]
  | .sliding _ =>
    let retained := if buffer.length = n then buffer.tail else buffer
    retained ++ [v]

def collect (kind : Grouping) (n : Nat) (buffer : List Value) (v : Value) : Action :=
  let updated := insert kind n buffer v
  if updated.length = n then
    let keep := match kind with
      | .disjoint => []
      | .sliding _ => updated
    .stop (.normal (.yieldArray updated (some (.grouping kind n keep))))
  else .more (.grouping kind n updated)

def receive (v : Value) : Cursor → Action
  | .finding x .unbounded => .more (.finding x .unbounded)
  | .finding x (.finite (n+1)) => .more (.finding x (.finite n))
  | .finding x (.finite 0) =>
    if ArraySearch.equal .includes v x then .closeMatch else .more (.finding x (.finite 0))
  | .grouping kind n buffer => collect kind n buffer v

def respond (c : Cursor) : Move → Action
  | .failed _ .typeError => .stop .typeError
  | .failed _ (.thrown e) => .stop (.throwValue e)
  | .exhausted => .stop (.normal (atEnd c))
  | .item v => receive v c

variable {S : Type}

def scan (ops : Hooks S) (r : Record) :
    Nat → Cursor → Heap S → Option (Outcome S Notice)
  | 0,_,_ => none
  | n+1,c,h => do
    let (move,t) ← step ops true r h
    match respond c move with
    | .stop exit => return (exit,t)
    | .closeMatch => close ops t r.iterator (.normal .found)
    | .more next => scan ops r n next t

inductive Visits (ops : Hooks S) (r : Record) :
    Cursor → Heap S → Outcome S Notice → Prop where
  | stopped (m : Moved ops true r h (v,t)) (exit : respond c v = .stop result) :
      Visits ops r c h (result,t)
  | matched (m : Moved ops true r h (v,t)) (hit : respond c v = .closeMatch)
      (closed : Closed ops t r.iterator (.normal .found) out) :
      Visits ops r c h out
  | continued (m : Moved ops true r h (v,t)) (progress : respond c v = .more next)
      (rest : Visits ops r next t out) : Visits ops r c h out

variable {ops : Hooks S} {r : Record} {n : Nat} {c : Cursor} {h : Heap S}
    {out other : Outcome S Notice}

theorem visited (ok : scan ops r n c h = some out) : Visits ops r c h out := by
  induction n generalizing c h with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    obtain ⟨⟨v,t⟩,m,done⟩ := Assign.bind_some_iff.mp ok
    have moved := step_iff.mp m
    dsimp only at done
    cases branch : respond c v with
    | stop result =>
      rw [branch] at done
      cases done
      exact .stopped moved branch
    | closeMatch =>
      rw [branch] at done
      exact .matched moved branch (close_iff.mp done)
    | more next =>
      rw [branch] at done
      exact .continued moved branch (ih done)

theorem enough (run : Visits ops r c h out) :
    ∃ bound, ∀ k ≥ bound, scan ops r k c h = some out := by
  induction run with
  | stopped moved exit =>
    refine ⟨1,?_⟩
    rintro (_|n) ge
    · cases ge
    rw [scan,moved.run]
    dsimp only [Bind.bind,Option.bind]
    rw [exit]
    rfl
  | matched moved hit closed =>
    refine ⟨1,?_⟩
    rintro (_|n) ge
    · cases ge
    rw [scan,moved.run]
    dsimp only [Bind.bind,Option.bind]
    rw [hit]
    exact close_iff.mpr closed
  | continued moved progress _ ih =>
    obtain ⟨bound,lower⟩ := ih
    refine ⟨bound+1,?_⟩
    rintro (_|n) ge
    · cases ge
    rw [scan,moved.run]
    dsimp only [Bind.bind,Option.bind]
    rw [progress]
    exact lower n (Nat.le_of_succ_le_succ ge)

theorem exists_iff : (∃ fuel, scan ops r fuel c h = some out) ↔ Visits ops r c h out := by
  constructor
  · rintro ⟨_,ok⟩; exact visited ok
  · intro run
    obtain ⟨bound,lower⟩ := enough run
    exact ⟨_,lower bound (Nat.le_refl _)⟩

theorem visits_unique (one : Visits ops r c h out) (two : Visits ops r c h other) :
    out = other := by
  obtain ⟨i,a⟩ := enough one
  obtain ⟨j,b⟩ := enough two
  exact Option.some.inj ((a (max i j) (Nat.le_max_left _ _)).symm.trans
    (b (max i j) (Nat.le_max_right _ _)))

end JsProof.Objects.Iteration.Proposal
