import ObjectIntlTestStringCases

/-!
Primitive conversion and ordinary option reads. The helper's object
owns toString and inherits no @@toPrimitive. The closure can return the
first captured text only when invoked with that receiver and no arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TestString
set_option exponentiation.threshold 4096
open Values (Text)
open Options (ascii Decision validate convert)
open Options.Choice (Store textValue)
open Digits.Access (Walk)

def Input.methodSlot : Input → Options.Choice.Input
  | .method t => .method t
  | _ => .missing

def codec : Strings.Codec :=
  {Options.Range.codec with number := fun n => if n = .ofInt (-1) then some (ascii "-1") else none}

def ops (x : Input) (id : SymbolId) : Strings.Ops Unit :=
  {Options.Choice.ops id x.methodSlot with codec:=codec}

def Converted (k : Site) (x : Input) (t : Text) :=
  ∀ id, Strings.Coerced (ops x id) (realm k x) x.value .string codec.asText (.normal t,realm k x)

theorem converted {x : Input} {t : Text} (k : Site) (available : usable x = true)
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

def decideOption (k : Site) (x : Input) : Decision :=
  match x.spelling with
  | none => .accepted (ascii k.fallback)
  | some t => validate k.choices t

def perform (k : Site) (x : Input) (id : SymbolId) : Option (Outcome Unit Decision) := do
  let h := realm k x
  let result ← get Options.Coercion.reject h 3 (Options.field k.key) (.object 3) 2
  result.bind fun value t =>
    if value = .undef then some (.normal (.accepted (ascii k.fallback)),t)
    else convert (ops x id) k.choices value t

theorem selection {k x} (valid : usable x = true) (id : SymbolId) :
    perform k x id = some (.normal (decideOption k x),realm k x) := by
  have steps : Walk Options.Coercion.reject (realm k x) 3 (bag k x) [k.key] :=
    Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _
  cases steps with
  | next found _ =>
    have eq := get_iff.mp found
    rw [lookup k x] at eq
    unfold perform
    dsimp only
    rw [eq]
    change (if x.value = .undef then some (Completion.normal (.accepted (ascii k.fallback)),realm k x)
      else convert (ops x id) k.choices x.value (realm k x)) = _
    cases e : x.spelling with
    | none => cases x <;> cases e;rfl
    | some t =>
      have defd : x.value ≠ .undef := by cases x <;> cases e <;> intro bad <;> cases bad
      have rendered : Strings.toText (ops x id) (realm k x) x.value = some (.normal t,realm k x) :=
        Strings.coerce_iff.mpr (converted k valid e id)
      rw [ite_eq_right defd,convert,guard,ite_eq_left defd,rendered,decideOption,e]
      rfl

def schedule (k : Site) : Decision → List String
  | .accepted _ => Options.names k.owner
  | .rangeError => k.through

structure Selected (k : Site) (x : Input) (d : Decision) : Prop where
  order : ∀ call, Walk call (realm k x) 3 (bag k x) (schedule k d)
  split : k.through ++ k.later = Options.names k.owner
  run : ∀ id, perform k x id = some (.normal d,realm k x)
  conversion : ∀ t, x.spelling = some t → Converted k x t
  rejected : d = .rangeError → ∃ t, x.spelling = some t ∧ ∀ c ∈ k.choices, ascii c ≠ t

theorem selected (k : Site) {x} (ok : usable x = true) : Selected k x (decideOption k x) := by
  refine ⟨fun call => Digits.Access.walk call rfl rfl (Digits.Access.plain _) _,
    partition _,selection ok,fun _ known => converted k ok known,?_⟩
  intro no
  unfold decideOption at no
  split at no
  · cases no
  next u eq => exact ⟨u,eq,Options.rejected no⟩

end JsProof.Objects.Intl.TestString
