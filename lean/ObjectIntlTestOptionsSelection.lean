import ObjectIntlTestOptionsSites

/-!
GetOption with a missing-value branch. Preserve the precise prefix
through validation failure. The closure's toString method checks its
receiver and arity before returning its captured first sample.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestOptions
open Values (Text)
open Options (ascii validate convert Decision)
open Options.Choice (textValue)
open Digits.Access (Walk)
open TestString (ops Input usable codec)
set_option exponentiation.threshold 4096

def entries (k : TextKey) : Input → Digits.Access.Entries
  | .missing => []
  | x => [(k.key,x.value)]

def bag (k x) := Digits.Access.literal (entries k x)
def realm (k : TextKey) (x : Input) : Heap Unit := ⟨[{},Options.Choice.object,{},bag k x],()⟩

def Converted (k : TextKey) (x : Input) (t : Text) :=
  ∀ id, Strings.Coerced (ops x id) (realm k x) x.value .string codec.asText (.normal t,realm k x)

theorem converted {x : Input} {t : Text} (k : TextKey) (available : usable x = true)
    (defined : x.spelling = some t) : Converted k x t := by
  intro id
  have valid : Strings.allowed t = true := by
    rw [usable,defined] at available;exact available
  cases x with
  | missing => cases defined
  | null | minusOne =>
    cases defined
    exact Strings.coerce_iff.mp (by rfl)
  | method s | text s =>
    cases defined
    refine .value (x:=textValue t) (Conversion.Exotic.run_iff.mp (by rfl)) ?_
    change (if Strings.allowed t then some (Completion.normal t) else none) = _
    rw [valid];rfl


def selectedValue (k : TextKey) (x : Input) := x.spelling.map (validate k.choices)
def schedule (k : TextKey) : Option Decision → List String
  | some .rangeError => k.through
  | _ => Options.names k.service

structure Selected (k : TextKey) (x : Input) (out : Option Decision) : Prop where
  order : ∀ call, Walk call (realm k x) 3 (bag k x) (schedule k out)
  split : k.through ++ k.later = Options.names k.service
  read : ∀ call, Get call (realm k x) 3 (Options.field k.key) (.object 3) 2 (.normal x.value,realm k x)
  missing : out = none ↔ x.value = .undef
  conversion : ∀ t, x.spelling = some t → Converted k x t
  checked : ∀ id d, out = some d → convert (ops x id) k.choices x.value (realm k x) =
    some (.normal d,realm k x)
  rejected : out = some .rangeError → ∃ t, x.spelling = some t ∧ ∀ c ∈ k.choices, ascii c ≠ t

theorem selected (k : TextKey) {x} (ok : usable x = true) : Selected k x (selectedValue k x) := by
  refine ⟨fun call => Digits.Access.walk call rfl rfl (Digits.Access.plain _) _, partition _,
    ?_,?_,fun _ known => converted k ok known,?_,?_⟩
  · intro call
    have steps : Walk call (realm k x) 3 (bag k x) [k.key] :=
      Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _
    have found : Digits.Access.peek (bag k x) k.key = x.value := by
      cases x with
      | missing => rfl
      | _ => simp only [Digits.Access.peek,bag,entries,Digits.Access.literal,List.foldl_cons,
                List.foldl_nil,Digits.Access.put,Object.own_put]; rfl
    cases steps with
    | next item _ => rw [found] at item; exact item
  · cases x <;> constructor <;> intro h <;> cases h <;> rfl
  · intro id d eq
    rw [selectedValue] at eq
    cases e : x.spelling with
    | none => rw [e] at eq;cases eq
    | some t =>
      rw [e] at eq
      cases eq
      have defd : x.value ≠ .undef := by cases x <;> cases e <;> intro bad <;> cases bad
      have rendered : Strings.toText (ops x id) (realm k x) x.value = some (.normal t,realm k x) :=
        Strings.coerce_iff.mpr (converted k ok e id)
      rw [convert,guard,ite_eq_left defd,rendered]; rfl
  · intro no
    rw [selectedValue] at no
    cases e : x.spelling with
    | none => rw [e] at no; cases no
    | some t =>
      rw [e] at no
      exact ⟨t,rfl,Options.rejected (Option.some.inj no)⟩

end JsProof.Objects.Intl.TestOptions
