import Test262JSONRaw

/-! ECMA-262 (2026) §25.5.1. Distinguish a raw value, a fresh
ordinary object with the same public property, an empty literal
and a primitive. The fresh symbol identifier is immaterial. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawBrand
open Objects
open Objects.JSONRaw (State Coherent isRaw frozen key value)
open JSONRaw (Argument)
open GeneratorMeta (V)
open Values (Text Datum)
open Objects.Assign (bind_some_iff)

inductive Expr where
  | input (a : Argument)
  | raw (a : Argument)
  | copy (source : Text)
  deriving Repr, Lean.ToExpr

def ordinary (s : State) (o : Object) : V × State :=
  let (i,t) := s.allocate o
  (.object i,t)

def literal (array : Bool) : Object :=
  if array then Arrays.build (some 1) 0 [] else Reviver.fresh 0

def duplicate (xs : Text) := (Reviver.fresh 0).put key (.fresh (value xs))

def evaluate (s : State) : Expr → Option (V × State)
  | .input (.number x) => do
    let n ← JSONDecimal.convert x
    return (.primitive (.number n),s)
  | .input (.plain d) => some (.primitive d,s)
  | .input (.symbol _) => some (.symbol 0,s)
  | .input (.empty array) => some (ordinary s (literal array))
  | .copy xs => some (ordinary s (duplicate xs))
  | .raw a => do
    let .made i t ← JSONRaw.invoke s a | none
    return (.object i,t)

theorem symbol_independent (s : State) (i : Nat) : isRaw s (.symbol i) = false := rfl

theorem copy_property (xs : Text) :
    (duplicate xs).own key = some (.fresh (value xs)) := Object.own_put ..

def branded : Expr → Bool
  | .raw _ => true
  | _ => false

inductive Computed (s : State) : Expr → V → State → Prop where
  | number : JSONDecimal.Converts x n → Computed s (.input (.number x)) (.primitive (.number n)) s
  | plain : Computed s (.input (.plain d)) (.primitive d) s
  | symbol : Computed s (.input (.symbol description)) (.symbol sym) s
  | empty : s.allocate (literal array) = (i,t) → Computed s (.input (.empty array)) (.object i) t
  | copy : s.allocate (duplicate xs) = (i,t) → Computed s (.copy xs) (.object i) t
  | raw : JSONRaw.Called s a (.made i t) → Computed s (.raw a) (.object i) t

theorem computed {s e v t} (ok : evaluate s e = some (v,t)) : Computed s e v t := by
  cases e with
  | raw a =>
    rw [evaluate] at ok
    obtain ⟨out,created,last⟩ := bind_some_iff.mp ok
    cases out with
    | made =>
      cases last
      exact .raw (JSONRaw.called created)
    | _ => cases last
  | copy => cases ok;exact .copy rfl
  | input a =>
    cases a with
    | number =>
      rw [evaluate] at ok
      obtain ⟨_,rounded,last⟩ := bind_some_iff.mp ok
      cases last
      exact .number (JSONDecimal.convert_iff.mp rounded)
    | plain => cases ok;exact .plain
    | symbol => cases ok;exact .symbol
    | empty => cases ok;exact .empty rfl

theorem exact_brand {s e v t} (valid : Coherent s) (done : Computed s e v t) :
    isRaw t v = branded e ∧ Coherent t := by
  cases done with
  | plain | symbol | number => exact ⟨rfl,valid⟩
  | copy made | empty made =>
    cases made
    exact ⟨Objects.JSONRaw.ordinary valid _,Objects.JSONRaw.unchanged valid _⟩
  | raw call =>
    cases call with
    | parse _ parsed =>
      cases parsed with
      | success _ made =>
        cases made
        exact ⟨Objects.JSONRaw.branded _ _,Objects.JSONRaw.preserves valid _⟩

end JsProof.Test262.JSONRawBrand
