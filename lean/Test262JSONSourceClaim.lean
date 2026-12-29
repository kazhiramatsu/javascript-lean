import Test262JSONOriginLinks
import Test262JSONSourceHelpers

/-! Resolve the caller's member paths in the post-reviver heap.
Every traversed field must be a data property on the receiver.
A key-list assertion also excludes any own symbols. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONSourceClaim
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONDirect (Literal)
open Objects.Assign (bind_some_iff)
open JSONContext (State)

inductive Want where
  | value (literal : Literal)
  | names (keys : List Text)
  | array (values : List Literal)
  deriving Repr, Lean.ToExpr

structure Claim where
  path : List Key
  want : Want
  deriving Repr, Lean.ToExpr

def follow (s : State) : V → List Key → Option V
  | v,[] => some v
  | .object i,k::tail => do
    let o ← s.node i
    let .data v _ _ _ ← o.own k | none
    follow s v tail
  | _,_ => none

inductive Follows (s : State) : V → List Key → V → Prop where
  | here : Follows s v [] v
  | field (got : ∀ getter, Get getter s i k (.object i) 1 (.normal v,s))
      (rest : Follows s v tail out) : Follows s (.object i) (k::tail) out

theorem followed {s v path out} (ok : follow s v path = some out) :
    Follows s v path out := by
  induction path generalizing v with
  | nil => cases ok; exact .here
  | cons k tail ih =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      rw [follow] at ok
      obtain ⟨o,node,ok⟩ := bind_some_iff.mp ok
      obtain ⟨d,slot,ok⟩ := bind_some_iff.mp ok
      cases d with
      | accessor => cases ok
      | data => exact .field (fun _ => ⟨_,.own node slot,.data⟩) (ih ok)

def same (v : V) (lit : Literal) : Bool :=
  lit.eval.any fun wanted => decide (v = .primitive wanted)

def allElements (s : State) (i : ObjectId) : Nat → List Literal → Bool
  | _,[] => true
  | n,want::rest =>
    (follow s (.object i) [Assign.indexKey n]).any fun item =>
      same item want && allElements s i (n+1) rest

inductive Reads (s : State) (i : ObjectId) : Nat → List Literal → Prop where
  | nil : Reads s i n []
  | cons (got : Follows s (.object i) [Assign.indexKey n] (.primitive d))
      (wanted : lit.eval = some d) (others : Reads s i (n+1) rest) : Reads s i n (lit::rest)

theorem same_value {v lit} (ok : same v lit = true) :
    ∃ d, lit.eval = some d ∧ v = .primitive d := by
  unfold same at ok
  cases expected : lit.eval with
  | none => rw [expected] at ok; cases ok
  | some d =>
    rw [expected] at ok
    exact ⟨d,rfl,of_decide_eq_true ok⟩

theorem elements_read {s i n xs} (ok : allElements s i n xs = true) : Reads s i n xs := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    rw [allElements] at ok
    cases elem : follow s (.object i) [Assign.indexKey n] with
    | none => rw [elem] at ok; cases ok
    | some v =>
      rw [elem] at ok
      obtain ⟨eq,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨d,want,rfl⟩ := same_value eq
      exact .cons (followed elem) want (ih tail)

def answer (s : State) : V → Want → Bool
  | v,.value lit => same v lit
  | .object i,.names names =>
    (s.node i).any fun o => decide (o.ownKeys = names.map Key.string)
  | .object i,.array xs =>
    (follow s (.object i) [Assign.lengthKey]).any fun size =>
      decide (size = GeneratorMeta.num xs.length) && allElements s i 0 xs
  | _,_ => false

inductive Saw (s : State) : V → Want → Prop where
  | value (expected : lit.eval = some d) : Saw s (.primitive d) (.value lit)
  | names (node : s.node i = some o) (only : o.ownKeys = names.map Key.string) :
      Saw s (.object i) (.names names)
  | array (length : Follows s (.object i) [Assign.lengthKey] (GeneratorMeta.num xs.length))
      (items : Reads s i 0 xs) : Saw s (.object i) (.array xs)

theorem answered {s v want} (ok : answer s v want = true) : Saw s v want := by
  cases want with
  | value lit =>
    obtain ⟨d,expected,rfl⟩ := same_value (v:=v) (lit:=lit) ok
    exact .value expected
  | names names =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      rw [answer] at ok
      cases node : s.node i with
      | none => rw [node] at ok; cases ok
      | some o =>
        rw [node] at ok
        exact .names node (of_decide_eq_true ok)
  | array xs =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      rw [answer] at ok
      cases size : follow s (.object i) [Assign.lengthKey] with
      | none => rw [size] at ok; cases ok
      | some observed =>
        rw [size] at ok
        obtain ⟨equal,items⟩ := Bool.and_eq_true_iff.mp ok
        cases of_decide_eq_true equal
        exact .array (followed size) (elements_read items)

def holds (s : State) (root : V) (q : Claim) :=
  (follow s root q.path).any fun v => answer s v q.want

theorem read_claim {s root q} (ok : holds s root q = true) :
    ∃ v, Follows s root q.path v ∧ Saw s v q.want := by
  unfold holds at ok
  cases entry : follow s root q.path with
  | none => rw [entry] at ok; cases ok
  | some v =>
    rw [entry] at ok
    exact ⟨v,followed entry,answered ok⟩

end JsProof.Test262.JSONSourceClaim
