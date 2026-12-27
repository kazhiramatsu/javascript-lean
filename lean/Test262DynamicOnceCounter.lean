import Test262ModuleGlobalRun

/-!
Global property transitions for a Script followed by a separate Module. A successful module may observe the value left by its Script caller. The single increment reads a Number, stores the successor and returns the old value. Only 0 and 1 can reach the conversion site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open Values
open ModuleGlobal (Properties readData assign)

inductive Profile where
  | dependency
  | moduleSelf
  | scriptSelf
  deriving DecidableEq, Repr

structure Client where
  path : Text
  property : String
  expected : Nat
  deriving DecidableEq, Repr

def safe (key : String) : Bool :=
  ModuleGlobal.fresh key && !["global","isFirstScript","p"].contains key

def number (n : Nat) : Datum := .number (.ofNat n)

def write (s : Properties) (key : String) (n : Nat) :=
  assign s "" key (.literal (number n))

def initial (key : String) (s : Properties) : Option Bool := do
  let d ← readData key s
  return decide (d = .undef)

-- Use the live-binding model's binary64 successor, including the
-- exact-integer and range checks. The expression result is the old value.
def post (key : String) (s : Properties) : Option (Datum × Properties) := do
  let .number old ← readData key s | none
  let .scalar next ← ModuleLive.successor old | none
  return (.number old,← assign s "" key (.literal next))

def conditional (key : String) (s : Properties) (first : Bool) : Option (Datum × Properties) :=
  if first then do post key (← write s key 0)
  else post key s

def firstProps (key : String) : Properties :=
  [(key,.data (number 1)),(key,.data (number 0))]

def twiceProps (key : String) : Properties :=
  (key,.data (number 2)) :: firstProps key

theorem readHead (key : String) (v : Datum) (s : Properties) :
    readData key ((key,.data v) :: s) = some v := by
  rw [readData,ModuleGlobal.find,ite_eq_left rfl]

theorem uninitialized (key : String) :
    initial key [] = some true ∧
    conditional key [] true = some (number 0,firstProps key) ∧
    readData key (firstProps key) = some (number 1) := by
  refine ⟨rfl,?_,readHead _ _ _⟩
  change post key [(key,.data (number 0))] = _
  rw [post,readHead]
  rfl

theorem repeated (key : String) :
    initial key (firstProps key) = some false ∧
    conditional key (firstProps key) false = some (number 1,twiceProps key) ∧
    readData key (twiceProps key) = some (number 2) := by
  obtain ⟨_,_,head⟩ := uninitialized key
  refine ⟨?_,?_,readHead _ _ _⟩
  · rw [initial,head]; rfl
  · change post key (firstProps key) = _
    rw [post,head]; rfl

structure Start where
  props : Properties := []
  helpers : Nat := 0
  listeners : List Bool := []
  deriving DecidableEq, Repr

-- A Script's global var bindings are disjoint from the tested property.
-- The module's same-named vars inhabit its lexical environment. The flag
-- guarding the Script observer is sampled before the first increment.
def script (profile : Profile) (key : String) : Option Start := do
  match profile with
  | .moduleSelf => pure {}
  | .dependency =>
    let .globalObject ← ModuleGlobal.acquire ModuleGlobal.standard .helper | none
    pure {helpers := 1,listeners := [true]}
  | .scriptSelf =>
    let .globalObject ← ModuleGlobal.acquire ModuleGlobal.standard .helper | none
    let first ← initial key []
    let (_,s) ← conditional key [] first
    pure {props := s,helpers := 1,listeners := [first]}

def before (key : String) : Profile → Start
  | .moduleSelf => {}
  | .dependency => {helpers := 1,listeners := [true]}
  | .scriptSelf => {props := firstProps key,helpers := 1,listeners := [true]}

theorem before_module (k : Profile) (key : String) :
    script k key = some (before key k) := by
  cases k with
  | dependency | moduleSelf => rfl
  | scriptSelf =>
    change (do
      let (_,s) ← conditional key [] true
      pure (Start.mk s 1 [true])) = _
    rw [(uninitialized key).2.1]; rfl

end JsProof.Test262.DynamicOnce
