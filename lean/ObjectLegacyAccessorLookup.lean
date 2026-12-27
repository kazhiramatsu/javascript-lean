import ObjectLineageErrors
import ObjectDefineProperty
import ObjectRules

/-!
ECMA-262 (2025) §20.1.3.9, Normative Optional, Legacy. Lookup observes
an own descriptor before asking for a prototype. Either step may be
abrupt and have effects. A missing descriptor and a missing accessor
component have different continuations.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Legacy
open Properties

inductive Side where
  | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | define (side : Side)
  | lookup (side : Side)
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .define .getter => "__defineGetter__"
  | .define .setter => "__defineSetter__"
  | .lookup .getter => "__lookupGetter__"
  | .lookup .setter => "__lookupSetter__"

def Method.arity : Method → Nat
  | .define _ => 2
  | .lookup _ => 1

def Side.select (side : Side) : Descriptor → Value
  | .data .. => .undef
  | .accessor g s .. => ((if side = .getter then g else s).map Value.object).getD .undef

def Side.fields (side : Side) (method : ObjectId) : Fields :=
  let flags : Fields := {enumerable := some true, configurable := some true}
  match side with
  | .getter => {flags with getter := some (some method)}
  | .setter => {flags with setter := some (some method)}

structure Operations (S : Type) where
  realm : Boxing.Realm S
  callable : Heap S → ObjectId → Bool
  propertyKey : Heap S → Value → Option (Outcome S Key)
  own : Heap S → ObjectId → Key → Option (Outcome S (Option Descriptor))
  parent : Heap S → ObjectId → Option (Outcome S (Option ObjectId))
  define : Heap S → ObjectId → Key → Fields → Option (Outcome S Unit)

variable {S : Type}

def lookup (ops : Operations S) (side : Side) (k : Key) (h : Heap S) (i : ObjectId) :
    Nat → Option (Outcome S Value)
  | 0 => none
  | n+1 => do
    let first ← ops.own h i k
    first.bind fun descriptor t => do
      if let some desc := descriptor then return (.normal (side.select desc),t)
      let next ← ops.parent t i
      next.bind fun parent u => do
        let some j := parent | return (.normal .undef,u)
        lookup ops side k u j n

inductive Lookup (ops : Operations S) (side : Side) (k : Key) :
    Heap S → ObjectId → Nat → Outcome S Value → Prop where
  | ownError : ops.own h i k = some (.typeError,t) →
      Lookup ops side k h i (n+1) (.typeError,t)
  | ownThrow : ops.own h i k = some (.throwValue e,t) →
      Lookup ops side k h i (n+1) (.throwValue e,t)
  | found : ops.own h i k = some (.normal (some d),t) →
      Lookup ops side k h i (n+1) (.normal (side.select d),t)
  | parentError : ops.own h i k = some (.normal none,t) →
      ops.parent t i = some (.typeError,u) → Lookup ops side k h i (n+1) (.typeError,u)
  | parentThrow : ops.own h i k = some (.normal none,t) →
      ops.parent t i = some (.throwValue e,u) →
      Lookup ops side k h i (n+1) (.throwValue e,u)
  | endOfChain : ops.own h i k = some (.normal none,t) →
      ops.parent t i = some (.normal none,u) → Lookup ops side k h i (n+1) (.normal .undef,u)
  | next : ops.own h i k = some (.normal none,t) →
      ops.parent t i = some (.normal (some j),u) →
      Lookup ops side k u j n out → Lookup ops side k h i (n+1) out

variable {ops : Operations S} {side : Side} {k : Key} {h t : Heap S}
  {i n : Nat} {out : Outcome S Value}

theorem Lookup.run (steps : Lookup ops side k h i n out) :
    lookup ops side k h i n = some out := by
  induction steps with
  | ownError first | ownThrow first | found first => rw [lookup,first]; rfl
  | parentError first parent | parentThrow first parent | endOfChain first parent =>
    rw [lookup,first]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [parent] <;> rfl
  | next first parent _ ih =>
    rw [lookup,first]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [parent]; exact ih

theorem lookup_iff : lookup ops side k h i n = some out ↔ Lookup ops side k h i n out := by
  refine ⟨?_,Lookup.run⟩
  induction n generalizing h i with
  | zero => intro bad; cases bad
  | succ n ih =>
    rw [lookup]
    cases first : ops.own h i k with
    | none => intro bad; cases bad
    | some r =>
      obtain ⟨c,t⟩ := r
      cases c with
      | typeError => intro ok; cases ok; exact .ownError first
      | throwValue => intro ok; cases ok; exact .ownThrow first
      | normal desc =>
        cases desc with
        | some d => intro ok; cases ok; exact .found first
        | none =>
          dsimp only [Bind.bind,Option.bind,Outcome.bind]
          cases parent : ops.parent t i with
          | none => intro bad; cases bad
          | some r =>
            obtain ⟨c,u⟩ := r
            cases c with
            | typeError => intro ok; cases ok; exact .parentError first parent
            | throwValue => intro ok; cases ok; exact .parentThrow first parent
            | normal object =>
              cases object with
              | none => intro ok; cases ok; exact .endOfChain first parent
              | some j => intro ok; exact .next first parent (ih ok)

theorem Lookup.unique {other} (a : Lookup ops side k h i n out)
    (b : Lookup ops side k h i n other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

theorem data_stops {v : Value} {w e c : Bool}
    (first : ops.own h i k = some (.normal (some (.data v w e c)),t)) :
    lookup ops side k h i (n+1) = some (.normal .undef,t) :=
  (Lookup.found (side := side) first).run

theorem counterpart_stops {other : Option ObjectId} {e c : Bool}
    (first : ops.own h i k = some (.normal (some
      (if side = .getter then .accessor none other e c else .accessor other none e c)),t)) :
    lookup ops side k h i (n+1) = some (.normal .undef,t) := by
  cases side <;> exact (Lookup.found first).run

end JsProof.Objects.Legacy
