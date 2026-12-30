import ObjectIntlNumeral

/-!
Only canonical ASCII tags in this fragment. The extension used as
a control can be structurally valid and unsupported. Unrelated locale
data remain abstract in the agreement lemma.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Numeral
open Values (Text)
open Options (ascii)

def known (x : Text) :=
  decide (x = ascii "latn" ∨ x = ascii "arab" ∨ x = ascii "deva" ∨ x = ascii "hanidec")

def unassigned (x : Text) :=
  ["invalid","invalid2","abc","abcd","abcde","abcdef","abcdefg","abcdefgh",
   "12345678","1234abcd","1234abcd-abc123"].any (fun w => decide (ascii w = x))

def system (x : Text) := LocaleOptions.inType x && (known x || unassigned x)

def english (s : Text) := decide (s = ascii "en" ∨ s = ascii "en-US")

def input (locale : Text) (opt : Option Text) : Option Request := do
  guard (opt.all system)
  if english locale then return ⟨locale,none,opt⟩
  let (base,tail) := if locale.take 5 = ascii "en-US" then
      (locale.take 5,locale.drop 5) else (locale.take 2,locale.drop 2)
  let e := tail.drop 6
  guard (english base && system e && decide (tag base e = locale))
  return ⟨base,some e,opt⟩

def standard : Catalog := ⟨ascii "latn",known,by rfl⟩

structure Data (d : Catalog) (q : Request) : Prop where
  default : d.defaultSystem = ascii "latn"
  extension : ∀ x, q.extension = some x → d.supports x = known x
  option : ∀ x, q.option = some x → d.supports x = known x

theorem sameStage {d : Catalog} {q : Request} (data : Data d q) :
    stage d q.extension = stage standard q.extension := by
  cases x : q.extension with
  | none => exact congrArg (fun t => Pick.mk t false) data.default
  | some e => rw [stage,stage,data.default,data.extension e x]; rfl

theorem agrees {d : Catalog} {q : Request} (data : Data d q) :
    resolve d q = resolve standard q := by
  have chosen : choose d q = choose standard q := by
    rw [choose,choose,sameStage data]
    cases e : q.option with
    | none => rfl
    | some opt => rw [revise,revise,data.option opt e]; rfl
  unfold resolve
  rw [chosen]

end JsProof.Objects.Intl.Numeral
