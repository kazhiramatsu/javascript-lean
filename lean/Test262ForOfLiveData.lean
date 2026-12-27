import Test262ForOfRead
import ObjectKeyedVisit

/-!
Live iteration of ordinary dense arrays, Maps and Sets. Each change
is checked in the state produced by its predecessor. Object 1 is the
collection and object 2 is the sole optional empty object literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
open JsProof.Objects

abbrev Atom := Objects.Value

/-- Direct property reads on fresh map result pairs are the only
observations of a pair. No pair is used as an object key. -/
inductive Sample where
  | one (v : Atom)
  | pair (k v : Atom)
  deriving DecidableEq, Lean.ToExpr

inductive Kind where
  | array | map | set
  deriving DecidableEq, Lean.ToExpr

def Kind.name : Kind → String
  | .array => "array" | .map => "map" | .set => "set"

def keyedKind (paired : Bool) : Keyed.Kind := if paired then .map else .set

def singletonId : Objects.ObjectId := 2

def registered : Keyed.Registered := fun _ => false

inductive Collection where
  | array (xs : List Atom)
  | keyed (paired : Bool) (xs : Keyed.Table)
  deriving Lean.ToExpr

def Collection.kind : Collection → Kind
  | .array _ => .array
  | .keyed paired _ => if paired then .map else .set

def Collection.Valid : Collection → Prop
  | .array _ => True
  | .keyed paired xs => Keyed.Valid registered (keyedKind paired) xs

inductive Edit where
  | push (x : Atom) | pop
  | keys (request : Keyed.Request)
  deriving Lean.ToExpr

/-- The array operations are confined to ordinary dense arrays with
writable length and default attributes. No accessors or proxies occur. -/
def change : Collection → Edit → Option Collection
  | .array xs,.push x => if xs.length < 4294967295 then some (.array (xs ++ [x])) else none
  | .array xs,.pop => some (.array xs.dropLast)
  | .keyed paired xs,.keys request => do
    let r ← Keyed.run registered (keyedKind paired) 1 xs request
    let .normal _ := r.reply | none
    pure (.keyed paired r.table)
  | _,_ => none

def edit : Collection → List Edit → Option Collection
  | c,[] => some c
  | c,e::es => (change c e).bind fun c' => edit c' es

inductive Changed : Collection → Edit → Collection → Prop
  | push {xs : List Atom} : xs.length < 4294967295 → Changed (.array xs) (.push x) (.array (xs ++ [x]))
  | pop : Changed (.array xs) .pop (.array xs.dropLast)
  | operation : Keyed.Executes registered (keyedKind paired) 1 xs req ⟨.normal v,ys⟩ →
      Changed (.keyed paired xs) (.keys req) (.keyed paired ys)

inductive Edited : Collection → List Edit → Collection → Prop
  | nil : Edited c [] c
  | cons : Changed c e m → Edited m es d → Edited c (e::es) d

theorem changed_iff {c e d} : change c e = some d ↔ Changed c e d := by
  constructor
  · intro ok
    cases c <;> cases e
    all_goals try contradiction
    · rw [change] at ok
      split at ok
      · rename_i lt
        cases ok
        exact .push lt
      · cases ok
    · cases ok; exact .pop
    · rename_i paired xs req
      rw [change] at ok
      cases h : Keyed.run registered (keyedKind paired) 1 xs req with
      | none => rw [h] at ok; cases ok
      | some r =>
        obtain ⟨reply,ys⟩ := r
        cases reply with
        | normal v =>
          rw [h] at ok
          cases ok
          exact .operation (Keyed.run_iff.mp h)
        | typeError | throwValue => rw [h] at ok; cases ok
  · intro h
    cases h with
    | pop => rfl
    | push lt => rw [change,ite_eq_left_of_eq_true _ _ (eq_true lt)]
    | operation op => rw [change,Keyed.run_iff.mpr op]; rfl

theorem edited_iff {c es d} : edit c es = some d ↔ Edited c es d := by
  induction es generalizing c with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro h; cases h; rfl
  | cons e es ih =>
    constructor
    · intro ok
      rw [edit] at ok
      obtain ⟨m,one,rest⟩ := GeneratorMeta.unpack ok
      exact .cons (changed_iff.mp one) (ih.mp rest)
    · intro h
      cases h with
      | cons one rest =>
        rw [edit,changed_iff.mpr one]
        exact ih.mpr rest

theorem Changed.preserves {c e d} (h : Changed c e d) (valid : c.Valid) :
    d.Valid ∧ d.kind = c.kind := by
  cases h with
  | push _ | pop => exact ⟨True.intro,rfl⟩
  | operation op => exact ⟨op.preserves valid,rfl⟩

theorem Edited.preserves {c es d} (h : Edited c es d) (valid : c.Valid) :
    d.Valid ∧ d.kind = c.kind := by
  induction h with
  | nil => exact ⟨valid,rfl⟩
  | cons one _ ih =>
    obtain ⟨vm,km⟩ := one.preserves valid
    obtain ⟨vd,kd⟩ := ih vm
    exact ⟨vd,kd.trans km⟩

end JsProof.Test262.ForOf.Live
