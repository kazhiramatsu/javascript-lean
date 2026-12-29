import Test262EnumerateOwnCollect

/-! Run setup, projection and assertions in source order. Nested reads
and SameValue comparisons include identity, also for fresh empty objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.EnumerateOwn
open Objects DescriptorScripts
abbrev Expression := DescriptorScripts.Expr

inductive Term where
  | plain (e : Expression)
  | array (e : Expression)
  | length (x : String)
  deriving Lean.ToExpr, Repr

inductive Item where
  | setup (s : DescriptorScripts.Statement)
  | query (target source : String) (api : Method)
  | same (left : Term) (right : Expression)
  deriving Lean.ToExpr, Repr

abbrev Program := List Item

def before (h : Store) : Item → Store
  | .setup s => declared h s
  | .query x .. => reserve h x
  | .same .. => h

def initial (p : Program) := p.foldl before fresh

def isArray (h : Store) : V → Bool
  | .object i => h.extra.arrays.contains i
  | _ => false

def keys := Method.listed (.enumerable .keys)
def lengthKey := Objects.Value.primitive (.text (Assignments.ascii "length"))

def inspect (h : Store) : Term → Option (V × Store)
  | .plain e => checkValue h e
  | .array e => do
    let (v,t) ← checkValue h e
    return (boolean (isArray t v),t)
  | .length x => do
    let (j,s) ← read h x keys
    let (.normal v,t) ← readValue s (.object j) lengthKey | none
    return (v,t)

inductive Observed (h : Store) : Term → V → Store → Prop where
  | plain : checkValue h e = some (v,t) → Observed h (.plain e) v t
  | array : checkValue h e = some (v,t) → Observed h (.array e) (boolean (isArray t v)) t
  | length : Projected h x keys j s →
      readValue s (.object j) lengthKey = some (.normal v,t) → Observed h (.length x) v t

theorem observed {h t : Store} {v : V} {term : Term} (ok : inspect h term = some (v,t)) : Observed h term v t := by
  cases term with
  | plain => exact .plain ok
  | array =>
    unfold inspect at ok
    obtain ⟨⟨value,s⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .array got
  | length =>
    unfold inspect at ok
    obtain ⟨⟨j,s⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨out,u⟩,seen,last⟩ := Assign.bind_some_iff.mp rest
    cases out with
    | normal => cases last; exact .length (projected made) seen
    | _ => cases last

def execute (strict : Bool) (h : Store) : Item → Option Store
  | .setup s => step strict false h s
  | .query x y m => do
    let (j,t) ← read h y m
    return bindName t x (.object j)
  | .same l r => do
    let (a,s) ← inspect h l
    let (b,t) ← checkValue s r
    guard (Test262.Properties.same a b)
    return t

inductive Action (strict : Bool) (h : Store) : Item → Store → Prop where
  | setup : Acts strict false h s t → Action strict h (.setup s) t
  | query : Projected h y m j t → Action strict h (.query x y m) (bindName t x (.object j))
  | same : Observed h l a s → checkValue s r = some (b,t) →
      Test262.Properties.same a b = true → Action strict h (.same l r) t

theorem action {h t : Store} {strict : Bool} {cmd : Item} (ok : execute strict h cmd = some t) : Action strict h cmd t := by
  cases cmd with
  | setup => exact .setup (step_iff.mp ok)
  | query =>
    unfold execute at ok
    obtain ⟨⟨i,s⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .query (projected ran)
  | same =>
    unfold execute at ok
    obtain ⟨⟨a,s⟩,left,right⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨b,u⟩,seen,endOk⟩ := Assign.bind_some_iff.mp right
    obtain ⟨agree,last⟩ := guard_then.mp endOk
    cases last
    exact .same (observed left) seen agree

inductive Steps (strict : Bool) : Store → Program → Prop where
  | done : Steps strict h []
  | next : Action strict h cmd t → Steps strict t rest → Steps strict h (cmd::rest)

def completes (strict : Bool) (h : Store) : Program → Bool
  | [] => true
  | cmd :: rest => (execute strict h cmd).any fun t => completes strict t rest

theorem steps {h : Store} {strict : Bool} {p : Program} (ok : completes strict h p = true) : Steps strict h p := by
  induction p generalizing h with
  | nil => exact .done
  | cons cmd rest ih =>
    rw [completes] at ok
    cases ran : execute strict h cmd with
    | none => rw [ran] at ok; cases ok
    | some t => rw [ran] at ok; exact .next (action ran) (ih ok)

def check (p : Program) := completes false (initial p) p && completes true (initial p) p

def Verified (p : Program) : Prop := ∀ strict, Steps strict (initial p) p

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp ok
  exact fun s => by cases s; exact steps sloppy; exact steps strict

end JsProof.Test262.EnumerateOwn
