import ObjectIntlTestOptionsSites

/-!
Boolean GetOption and the projected resolvedOptions rules. Locale data
may omit kn entirely. A specified hour12 chooses one of two pairs before
checking whether BestFitFormatMatcher actually selected an hour field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestOptions
open Options (ascii)
open Options.Choice (textValue)
open ArrayCallback (boolean truth indexValue)
open Digits.Access (walk Walk)
set_option exponentiation.threshold 4096

inductive Sample where
  | yes | no | positive | zero | missing
  deriving Repr, Lean.ToExpr, DecidableEq

def Sample.value : Sample → Value
  | .yes => boolean true
  | .no => boolean false
  | .positive => indexValue 888
  | .zero => indexValue 0
  | .missing => .undef

def Sample.request : Sample → Option Bool
  | .yes | .positive => some true
  | .no | .zero => some false
  | .missing => none

def requests (k : Flag) : List Sample :=
  [.yes,.no,.positive,.zero] ++ if k.noReturn then [] else [.missing]

def flagEntries (k : Flag) (v : Sample) : Digits.Access.Entries :=
  if v.request.isSome then (k.key,v.value) :: k.extras else k.extras

def flagBag (k : Flag) (v : Sample) := Digits.Access.literal (flagEntries k v)

def flagHeap (k : Flag) (v : Sample) : Heap Unit := ⟨[{},flagBag k v],()⟩

def toBoolean (v : Value) : Option Bool :=
  if v = .undef then none else some (truth v)

def numericField (o : Object) (s : String) :=
  decide (Digits.Access.peek o s = textValue (ascii "numeric"))

structure ReadFlag (k : Flag) (v : Sample) : Prop where
  reads : ∀ call, Walk call (flagHeap k v) 1 (flagBag k v) (Options.names k.service)
  selected : ∀ call, Get call (flagHeap k v) 1 (Options.field k.key) (.object 1) 2 (.normal v.value,flagHeap k v)
  converted : toBoolean v.value = v.request
  extras : ∀ active, k = .hour12 active →
    numericField (flagBag k v) "hour" = active ∧ numericField (flagBag k v) "minute" = active

theorem flagRead (k : Flag) (v : Sample) : ReadFlag k v := by
  refine ⟨fun call => walk call rfl rfl (Digits.Access.plain _) _,?_,?_,?_⟩
  · intro call
    have seen : Walk call (flagHeap k v) 1 (flagBag k v) [k.key] :=
      walk call rfl rfl (Digits.Access.plain _) _
    have item : Digits.Access.peek (flagBag k v) k.key = v.value := by
      cases k with
      | hour12 b => cases b <;> cases v <;> rfl
      | _ => cases v <;> rfl
    cases seen with
    | next found _ => rw [item] at found;exact found
  · cases v <;> rfl
  · intro b eq
    subst k
    cases b <;> cases v <;> exact ⟨rfl,rfl⟩

inductive Cycle where
  | h11 | h12 | h23 | h24
  deriving Repr, Lean.ToExpr, DecidableEq

def Cycle.is12 : Cycle → Bool
  | .h11 | .h12 => true
  | .h23 | .h24 => false

structure Data where
  punctuation : Bool
  kn : Option Bool
  standard : Cycle
  zeroBased12 : Bool
  zeroBased24 : Bool
  matchedHour : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Data.cycle (d : Data) : Option Bool → Cycle
  | none => d.standard
  | some true => if d.zeroBased12 then .h11 else .h12
  | some false => if d.zeroBased24 then .h23 else .h24

theorem cycleRequest (d : Data) (b : Bool) : (d.cycle (some b)).is12 = b := by
  cases b <;> rw [Data.cycle] <;> split <;> rfl

def Data.conditions (d : Data) : Flag → Prop
  | .punctuation => d.punctuation = false
  | .numeric => True
  | .hour12 extra => d.matchedHour = extra

/-- A present kn key supports both boolean spellings. The resolved key
is absent when kn isn't among the implementation's relevant keys. -/
def project (d : Data) (k : Flag) (x : Option Bool) : Option Value :=
  match k with
  | .punctuation => some (boolean (x.getD d.punctuation))
  | .numeric => d.kn.map (fun defaultValue => boolean (x.getD defaultValue))
  | .hour12 _ => if d.matchedHour then some (boolean (d.cycle x).is12) else none

/-- The helper compares Boolean(value) for each supplied value. Its
missing-value trial checks an explicit fallback for ignorePunctuation,
or membership in [true, false] otherwise. -/
def agrees (k : Flag) (v : Sample) (result : Option Value) : Prop :=
  if k.noReturn then result = none else
  (k = .numeric ∧ result = none) ∨
    match v with
    | .missing =>
      if k = .punctuation then result = some (boolean false)
      else ∃ b, result = some (boolean b)
    | _ => result = some (boolean (truth v.value))

theorem agreed (d : Data) (k : Flag) (v : Sample) (admissible : d.conditions k) :
    agrees k v (project d k v.request) := by
  cases k with
  | punctuation =>
    change d.punctuation = false at admissible
    rw [project,admissible]
    apply Or.inr
    cases v <;> rfl
  | numeric =>
    rw [project]
    cases x : d.kn with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some b =>
      apply Or.inr
      cases v with
      | missing => exact ⟨b,rfl⟩
      | _ => rfl
  | hour12 extra =>
    change d.matchedHour = extra at admissible
    rw [project,admissible]
    cases extra with
    | false => rfl
    | true =>
      apply Or.inr
      cases v with
      | missing => exact ⟨d.standard.is12,rfl⟩
      | yes | positive => exact congrArg (fun b => some (boolean b)) (cycleRequest d true)
      | no | zero => exact congrArg (fun b => some (boolean b)) (cycleRequest d false)

theorem punctuationFallback (d : Data) :
    agrees .punctuation .missing (project d .punctuation none) ↔ d.punctuation = false := by
  constructor
  · intro h
    rcases h with h | h
    · cases h.1
    · change some (boolean d.punctuation) = some (boolean false) at h
      cases x : d.punctuation with
      | false => rfl
      | true => rw [x] at h; cases h
  · exact agreed d .punctuation .missing

structure FlagPassed (k : Flag) (x : Sample) : Prop where
  read : ReadFlag k x
  exposed : ∀ d : Data, d.conditions k →
    ResultField.Fresh k.key (project d k x.request) ∧ agrees k x (project d k x.request)

theorem flagPassed (k : Flag) (x : Sample) : FlagPassed k x :=
  ⟨flagRead ..,fun d ok => ⟨ResultField.fresh ..,agreed d k x ok⟩⟩

end JsProof.Objects.Intl.TestOptions
