import ObjectIntlGroupDigits
import ObjectIntlExponentCompute
import ObjectIntlSignPartsBound

/-!
ECMA-402 (2026) §§16.1.1–2. Without explicit digit options compact
notation selects morePrecision with fractional range 0…0 and significant
range 1…2. ILD tables below apply only to the bounded market and power
combinations checked by the callers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Compact
open Values (Text)
open Sign (Site Data Parts part profile)
open Options (ascii)
open Digits.Access (literal Walk peek plain walk)

inductive Width where
  | short | long
  deriving Repr, Lean.ToExpr, DecidableEq

def Width.name : Width → String
  | .short => "short"
  | .long => "long"

def options (w : Width) :=
  [("notation",Sign.string "compact"),("compactDisplay",Sign.string w.name)]

def bag (w : Width) := literal (options w)
def slots : Digits.Parts := ⟨some ⟨0,0⟩,some ⟨1,2⟩,1,.more⟩

def choose (hasSD hasFD : Bool) : Option Digits.Parts :=
  let needSD := hasSD
  let needFD := !hasSD && hasFD
  if !needSD && !needFD then some slots else none

theorem selected {hasSD hasFD} :
    choose hasSD hasFD = some slots ↔ hasSD = false ∧ hasFD = false := by
  cases hasSD <;> cases hasFD <;> decide

structure Initialized (w : Width) : Prop where
  reads : ∀ c : Calls Unit, Walk c ⟨[{},bag w],()⟩ 1 (bag w) (Options.names .number)
  compact : peek (bag w) "notation" = Sign.string "compact"
  size : peek (bag w) "compactDisplay" = Sign.string w.name
  group : peek (bag w) "useGrouping" = .undef
  defaults : peek (bag w) "roundingPriority" = .undef ∧
    peek (bag w) "minimumSignificantDigits" = .undef ∧
    peek (bag w) "maximumSignificantDigits" = .undef ∧
    peek (bag w) "minimumFractionDigits" = .undef ∧
    peek (bag w) "maximumFractionDigits" = .undef ∧ choose false false = some slots

theorem initialized (w : Width) : Initialized w :=
  ⟨fun c => walk c rfl rfl (plain _) _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def power (site : Site) (w : Width) (m : Int) : Int :=
  match site with
  | .de | .en =>
    if m ≥ 6 then 6 else if 3 ≤ m ∧ (site = .en ∨ w = .long) then 3 else 0
  | .ja | .ko | .zh =>
    if m ≥ 8 then 8 else if m ≥ 4 then 4 else if 3 ≤ m ∧ site = .ko then 3 else 0

def label (units : Text) := part "compact" units

def western (l : Site) (w : Width) (e : Int) : Parts :=
  match l,w with
  | .de,.short => [Sign.literal 160,label (ascii "Mio.")]
  | .de,.long => [Sign.literal 32,label (ascii (if e = 6 then "Millionen" else "Tausend"))]
  | _,.short => [label (ascii (if e = 6 then "M" else "K"))]
  | _,.long => [Sign.literal 32,label (ascii (if e = 6 then "million" else "thousand"))]

def suffix (l : Site) (w : Width) (e : Int) : Parts :=
  if e = 0 then [] else match l with
  | .de | .en => western l w e
  | .ja => [label [if e = 8 then 20740 else 19975]]
  | .zh => [label [if e = 8 then 20740 else 33836]]
  | .ko => [label [if e = 8 then 50613 else if e = 4 then 47564 else 52380]]

def grouped (site : Site) (b : Round.Body) :=
  GroupDigits.numeral .min2 3 (if site = .de then [46] else [44]) (profile site).dot b

def layout (site : Site) (w : Width) (r : Exponent.Result) : Parts :=
  grouped site (r.raw.layout 1 false) ++ suffix site w r.power

end JsProof.Objects.Intl.Compact
