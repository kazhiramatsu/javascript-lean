import Test262ComputedPowerSyntax

/-!
The original decimal lexer handles maximal tokens. Restricted productions track no-LineTerminator. Decimal literals are decoded independently on both sides of every SameValue comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)
open Classes.DecimalKeys (Tag)

abbrev Tokens := Classes.DecimalKeys.Tokens
def lex := Classes.DecimalKeys.lexAll

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],t => some t
  | k::ks,.plain a::t => if k = a.kind then take ks t else none
  | _,_ => none

def literal (restricted : Bool) : Tokens → Option (Number × Tokens)
  | .plain ⟨.natural n,line⟩::t =>
    if restricted && line then none else some (.ofNat n,t)
  | .decimal f line::t => do
    if restricted && line then none else pure (← f.value,t)
  | _ => none

inductive Literal : Bool → Tokens → Number → Tokens → Prop
  | natural (noBreak : (restricted && line) = false) :
    Literal restricted (.plain ⟨.natural n,line⟩::t) (.ofNat n) t
  | decimal (noBreak : (restricted && line) = false) (round : f.Rounded n) :
    Literal restricted (.decimal f line::t) n t

theorem literal_denotes {r ts n tail} (ok : literal r ts = some (n,tail)) :
    Literal r ts n tail := by
  unfold literal at ok
  split at ok
  · split at ok
    · cases ok
    · rename_i no
      cases ok
      exact .natural (Bool.eq_false_iff.mpr no)
  · split at ok
    · cases ok
    · rename_i no
      obtain ⟨_,hit,result⟩ := splitBind ok
      cases result
      exact .decimal (Bool.eq_false_iff.mpr no) (((Decimal.ofParts_iff _ _ _ _).mp hit).2.2)
  · cases ok

/-- The fixed-point value in the generated mixed cases is a separate
decimal literal. These facts make no statement about the key expression. -/
theorem four_bits : (Number.ofNat 4).bits = 0x4010000000000000 := by decide +kernel

def nearThree : Number := Number.ofBits 0x4007fe6d58c8eef2

theorem decimal_bits : (Fixed.mk 2999232 6).value = some nearThree := by decide +kernel

theorem nearThree_rounded : (Fixed.mk 2999232 6).Rounded nearThree :=
  ((Decimal.ofParts_iff _ _ _ _).mp decimal_bits).2.2

theorem decimal_unique {n : Number} (h : (Fixed.mk 2999232 6).Rounded n) :
    n = nearThree := Decimal.Rounded.unique h nearThree_rounded

def power : Tokens → Option Tokens
  | .power _::t => some t
  | _ => none

def expression (ts : Tokens) : Option (Expr × Tokens) := do
  match ts with
  | .plain ⟨.natural 2,_⟩::t =>
    let t ← power t
    pure (.square,← take [.natural 2] t)
  | _ =>
    let t ← take [.natural 1,.binary .add,.natural 2,.binary .subtract,.natural 3,
      .binary .multiply,.natural 4,.binary .divide,.natural 5] ts
    let t ← power t
    pure (.mixed,← take [.natural 6] t)

/-- A new key site can share an expression only after matching the entire
operand tree including the ** token and both exponent operands. -/
def same (e : Expr) (ts : Tokens) : Option Tokens := do
  let (parsed,t) ← expression ts
  if parsed = e then some t else none

theorem same_iff {e ts tail} : same e ts = some tail ↔ expression ts = some (e,tail) := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,read,ok⟩ := splitBind ok
    change (if v = e then some t else none) = some tail at ok
    split at ok
    next h => cases ok; rw [← h]; exact read
    next => cases ok
  · intro ok
    rw [same,ok]
    change (if e = e then some tail else none) = _
    exact ite_eq_left rfl

end Read

end JsProof.Test262.ComputedPower
