import Test262JSONForwardInputs

/-! The active reviver keeps the suffix of its expected key list.
Shift consumes that suffix physically. A private incrementing index
has the same observation with no write to the expected array. The
callback can inspect the source and value independently of a write. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardEffects
open Objects
open Values (Text)
open GeneratorMeta (Store V num)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONForwardWrite (read store)

inductive Edit where
  | once (property : Key)
  | write (property : Key) (n : Nat)
  | value (n : Nat)
  | origin (source : Option Text)
  deriving Repr, Lean.ToExpr

structure Branch where
  test : Text
  equal : Bool
  body : List Edit
  deriving Repr, Lean.ToExpr

structure Body where
  shift : Bool
  branches : List Branch
  deriving Repr, Lean.ToExpr

structure Cursor where
  pending : List Text
  done : Bool := false
  index : Nat := 0
  deriving Repr, Lean.ToExpr

abbrev State := Heap Cursor
abbrev Input := Option V

def choose (key : Text) : List Branch → List Edit
  | [] => []
  | b::bs => if decide (b.test = key) == b.equal then b.body else choose key bs

def takeKey (shift : Bool) (s : State) (key : Text) : Option State := do
  let current::tail := s.extra.pending | none
  guard (decide (key = current) && decide (s.extra.index < 9007199254740991))
  let idx := if shift then s.extra.index else s.extra.index+1
  return { s with extra := { s.extra with pending := tail, index := idx } }

theorem taken {shift s k t} (ok : takeKey shift s k = some t) :
    s.extra.pending = k :: t.extra.pending ∧ s.extra.index < 9007199254740991 ∧
    t.extra.index = (if shift then s.extra.index else s.extra.index+1) ∧
    t.nodes = s.nodes ∧ t.extra.done = s.extra.done := by
  unfold takeKey at ok
  cases list : s.extra.pending with
  | nil => rw [list] at ok; cases ok
  | cons x xs =>
    rw [list] at ok
    obtain ⟨_,both,ok⟩ := bind_some_iff.mp ok
    obtain ⟨eq,small⟩ := Bool.and_eq_true_iff.mp (acceptedGuard both)
    cases ok
    rw [of_decide_eq_true eq]
    exact ⟨rfl,of_decide_eq_true small,rfl,rfl,rfl⟩

def applyEdit (arg : Input) (i : ObjectId) (value : V) (origin : Option Text)
    (s : State) : Edit → Option State
  | .once k => do
    if s.extra.done then return s
    let input ← arg
    let t ← store s i k input
    return { t with extra := { t.extra with done := true } }
  | .write k n => store s i k (num n)
  | .value n => if value = num n then some s else none
  | .origin expected => if origin = expected then some s else none

def edits (arg : Input) (i : ObjectId) (value : V) (origin : Option Text) :
    List Edit → State → Option State
  | [],s => some s
  | step::tail,s => (applyEdit arg i value origin s step).bind (edits arg i value origin tail)

inductive Steps (arg : Input) (i : ObjectId) (v : V) (origin : Option Text) :
    List Edit → State → State → Prop where
  | nil : Steps arg i v origin [] s s
  | cons (applied : applyEdit arg i v origin s step = some t)
      (rest : Steps arg i v origin tail t u) : Steps arg i v origin (step::tail) s u

theorem recorded {arg i v origin steps s u}
    (ok : edits arg i v origin steps s = some u) : Steps arg i v origin steps s u := by
  induction steps generalizing s with
  | nil => cases ok; exact .nil
  | cons head xs ih =>
    obtain ⟨t,first,tail⟩ := bind_some_iff.mp ok
    exact .cons first (ih tail)

theorem skip_repeated {s : State} (yes : s.extra.done = true) (arg i value origin k) :
    applyEdit arg i value origin s (.once k) = some s := by
  rw [applyEdit,yes]
  rfl

def call (arg : Input) (p : Body) (s : State) (i : ObjectId) (k : Text) (v : V)
    (context : Option Reviver.Context) : Option (Outcome Cursor V) := do
  let some ctx := context | none
  guard (decide (s.node 0 = some {}))
  let t ← takeKey p.shift s k
  let u ← edits arg i v ctx.source (choose k p.branches) t
  if p.shift then
    let result ← read u i (.string k)
    return (.normal result,u)
  else return (.normal v,u)

def world (arg : Input) (p : Body) (source : Store) : Reviver.Ops Cursor :=
  { JSONReviver.ordinary source JSONReviver.noGetters (fun _ _ _ _ => none) with
    call := call arg p }

def Observed (arg : Input) (p : Body) (source : Store) :=
  ∀ {s i k v ctx out}, (world arg p source).call s i k v ctx = some out →
    ∃ c t u result, ctx = some c ∧ JSONForwardWrite.Observed s c ∧
      s.extra.pending = k :: t.extra.pending ∧ t.nodes = s.nodes ∧
      t.extra.done = s.extra.done ∧ s.extra.index < 9007199254740991 ∧
      t.extra.index = (if p.shift then s.extra.index else s.extra.index+1) ∧
      Steps arg i v c.source (choose k p.branches) t u ∧
      out = (.normal result,u) ∧
      if p.shift then Get JSONReviver.noGetters u i (.string k) (.object i) u.nodes.length
        (.normal result,u)
      else result = v

theorem observed (arg p source) : Observed arg p source := by
  intro s i k v ctx out ok
  change call arg p s i k v ctx = _ at ok
  cases ctx with
  | none => cases ok
  | some c =>
    unfold call at ok
    obtain ⟨_,proto,ok⟩ := bind_some_iff.mp ok
    obtain ⟨t,advance,ok⟩ := bind_some_iff.mp ok
    obtain ⟨u,writes,ok⟩ := bind_some_iff.mp ok
    obtain ⟨labels,size,count,frame,done⟩ := taken advance
    have safe := JSONForwardWrite.observed s (of_decide_eq_true (acceptedGuard proto)) c
    cases shift : p.shift with
    | true =>
      rw [shift] at ok count
      obtain ⟨result,got,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact ⟨c,t,u,result,rfl,safe,labels,frame,done,size,count,recorded writes,rfl,
        JSONForwardWrite.read_get got⟩
    | false =>
      rw [shift] at ok count
      cases ok
      exact ⟨c,t,u,v,rfl,safe,labels,frame,done,size,count,recorded writes,rfl,rfl⟩

end JsProof.Test262.JSONForwardEffects
