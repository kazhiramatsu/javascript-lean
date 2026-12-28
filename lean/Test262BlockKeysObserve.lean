import Test262BlockKeysInvoke

/-!
The helper returns fresh arrays of keys. Each following assertion performs an ordinary read, including prototype lookup for an out-of-range index. Literal comparisons here involve only strings, nonnegative naturals and undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

inductive Query where
  | length
  | index (n : Nat)
  deriving Lean.ToExpr

def Query.key : Query → Key
  | .length => Assign.lengthKey
  | .index n => Assign.indexKey n

inductive Literal where
  | number (n : Nat)
  | string (s : Text)
  | undefined
  deriving Lean.ToExpr

def Literal.value : Literal → V
  | .number n => num n
  | .string s => text s
  | .undefined => .undef

structure Claim where
  query : Query
  expected : Literal
  message : Text
  deriving Lean.ToExpr

structure Round where
  input : Input
  checks : List Claim
  deriving Lean.ToExpr

inductive Program where
  | props (rs : List Round)
  | captures (a b c : Nat)
  deriving Lean.ToExpr

def verify (h : Realm) (i : ObjectId) : List Claim → Bool
  | [] => true
  | c :: cs =>
    decide (read h i c.query.key = some c.expected.value) && verify h i cs

inductive Observed (h : Realm) (i : ObjectId) : List Claim → Prop where
  | nil : Observed h i []
  | cons {c : Claim} (got : read h i c.query.key = some c.expected.value)
      (tail : Observed h i cs) : Observed h i (c::cs)

theorem verify_iff {h i cs} : verify h i cs = true ↔ Observed h i cs := by
  induction cs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons c cs ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨r,t⟩ => .cons r t,fun e => by cases e;exact ⟨by assumption,by assumption⟩⟩

theorem Observed.reads {h i cs} (e : Observed h i cs) :
    ∀ c ∈ cs, Get SearchEffects.total h i c.query.key (.object i)
      h.nodes.length (.normal c.expected.value,h) := by
  induction e with
  | nil => intro c mem; cases mem
  | cons got _ ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact read_access got
    · exact ih _ rest

/-- The previous subject is replaced by each new return. The array
heap, including earlier allocations, persists across all calls. -/
def run : Realm → Option ObjectId → List Round → Option (Realm × Option ObjectId)
  | h,previous,[] => some (h,previous)
  | h,_,r :: rs => do
    let (i,t) ← returned r.input h
    guard (verify t i r.checks)
    run t (some i) rs

inductive Series : Realm → Option ObjectId → List Round → Realm → Option ObjectId → Prop where
  | nil : Series h previous [] h previous
  | cons {r : Round} (called : Returned r.input h i t ks)
      (checked : Observed t i r.checks)
      (rest : Series t (some i) rs u finalId) :
      Series h previous (r::rs) u finalId

theorem run_iff {h previous rs u finalId} :
    run h previous rs = some (u,finalId) ↔ Series h previous rs u finalId := by
  induction rs generalizing h previous with
  | nil =>
    constructor
    · intro w; cases w; exact .nil
    · intro w; cases w; rfl
  | cons r rs ih =>
    constructor
    · intro w
      obtain ⟨⟨i,t⟩,body,w⟩ := unpack w
      obtain ⟨_,tests,w⟩ := unpack w
      obtain ⟨_,called⟩ := returned_iff.mp body
      exact .cons called (verify_iff.mp (allowed tests)) (ih.mp w)
    · intro w
      cases w with
      | cons called checked rest =>
        exact repack (returned_iff.mpr ⟨_,called⟩)
          (repack (permit (verify_iff.mpr checked)) (ih.mpr rest))

/-- For any nonempty series the final subject is a genuine fresh result,
including its full key sequence, and all its asserted reads are pure. -/
theorem last_round {head h previous r u finalId}
    (s : Series h previous (head ++ [r]) u finalId) :
    ∃ prior i ks, finalId = some i ∧ Returned r.input prior i u ks ∧ Observed u i r.checks := by
  induction head generalizing h previous with
  | nil =>
    cases s with
    | cons body checks rest =>
      cases rest
      exact ⟨_,_,_,rfl,body,checks⟩
  | cons _ _ ih =>
    cases s with
    | cons _ _ rest => exact ih rest

end JsProof.Test262.BlockKeys
