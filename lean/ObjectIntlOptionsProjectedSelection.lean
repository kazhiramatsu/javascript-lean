import ObjectIntlOptionsProjectedFields

/-!
Read the ordinary properties through the selected option. Run ToString
with the original receiver when the option is an object. GetOption uses
the entire UTF-16 spelling. An invalid spelling cuts off later Gets even
for a field that would have been omitted from resolvedOptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionsProjected
open Values (Text)
open Options (ascii validate Decision convert)
open Options.Choice (Input textValue Store ops convertOps)
open Digits.Access (Walk peek)

def Field.position : Field → Nat
  | .style => 2
  | .currency => 4
  | .unit => 7
  | .notation => 8
  | .rounding => 15
  | .compact => 18
  | .sign => 20

def Field.through (k : Field) := (Options.names .number).take k.position ++ [k.key]
def Field.tail (k : Field) := (Options.names .number).drop (k.position + 1)

theorem partition (k : Field) : k.through ++ k.tail = Options.names .number := by
  cases k <;> rfl

def schedule (k : Field) : Decision → List String
  | .accepted _ => Options.names .number
  | .rangeError => k.through

def realm (s : Site) (x : Input) : Store := ⟨[{},Options.Choice.object,{},bag s x],()⟩

def decision (k : Field) (x : Input) : Decision :=
  match x.text with
  | none => .accepted k.fallback
  | some t => validate k.choices t

def usable (x : Input) : Bool := (x.text.map Strings.allowed).getD true

def perform (s : Site) (x : Input) (id : SymbolId) : Option (Outcome Unit Decision) := do
  let h := realm s x
  let result ← get Options.Coercion.reject h 3 (Options.field s.field.key) (.object 3) 2
  result.bind fun value t =>
    if value = .undef then some (.normal (.accepted s.field.fallback),t)
    else convert (ops id x) s.field.choices value t

def Coerced (s : Site) (x : Input) :=
  ∀ id text, x.text = some text →
    Strings.Coerced (ops id x) (realm s x) x.value .string Options.Range.codec.asText
      (.normal text,realm s x)

theorem coerced (s : Site) {x : Input} (ok : usable x = true) : Coerced s x := by
  intro id t someText
  have primitive : Conversion.Exotic.run (convertOps x) id (realm s x) (some .string) x.value =
      some (.normal (textValue t),realm s x) := by
    cases x with
    | missing => cases someText
    | string | method => cases someText;rfl
  refine .value (x:=textValue t) (Conversion.Exotic.run_iff.mp primitive) ?_
  rw [usable,someText] at ok
  change (if Strings.allowed t then some (Completion.normal t) else none) = _
  rw [show Strings.allowed t = true from ok];rfl

theorem selection {s x} (source : closed s x = true) (converted : Coerced s x) (id : SymbolId) :
    perform s x id = some (.normal (decision s.field x),realm s x) := by
  have steps : Walk Options.Coercion.reject (realm s x) 3 (bag s x) [s.field.key] :=
    Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _
  cases steps with
  | next found _ =>
    have eq := get_iff.mp found
    rw [lookup source] at eq
    unfold perform
    dsimp only
    rw [eq]
    change (if x.value = .undef then some (Completion.normal (.accepted s.field.fallback),realm s x)
      else convert (ops id x) s.field.choices x.value (realm s x)) = _
    cases e : x.text with
    | none => cases x <;> cases e; rfl
    | some t =>
      have defd : x.value ≠ .undef := by cases x <;> cases e <;> intro bad <;> cases bad
      have rendered : Strings.toText (ops id x) (realm s x) x.value = some (.normal t,realm s x) :=
        Strings.coerce_iff.mpr (converted id t e)
      rw [ite_eq_right defd,convert,guard,ite_eq_left defd,rendered,decision,e]
      rfl

structure Selected (s : Site) (x : Input) (d : Decision) : Prop where
  declared : closed s x = true
  lookup : peek (bag s x) s.field.key = x.value
  order : ∀ call, Walk call (realm s x) 3 (bag s x) (schedule s.field d)
  split : s.field.through ++ s.field.tail = Options.names .number
  conversion : Coerced s x
  ran : ∀ id, perform s x id = some (.normal d,realm s x)
  valid : ∀ t, d = .accepted t → validate s.field.choices t = .accepted t
  invalid : d = .rangeError → ∃ t, x.text = some t ∧ ∀ c ∈ s.field.choices, ascii c ≠ t

theorem selected {s x} (source : closed s x = true) (good : usable x = true) :
    Selected s x (decision s.field x) := by
  have text := coerced s good
  refine ⟨source,lookup source,fun call => Digits.Access.walk call rfl rfl
    (Digits.Access.plain _) _,partition _,text,selection source text,?_,?_⟩
  · intro t yes
    unfold decision at yes
    split at yes
    · cases yes;exact default_legal _
    next u eq =>
      have keep := yes
      unfold validate at yes
      split at yes
      · cases yes;exact keep
      · cases yes
  · intro no
    unfold decision at no
    split at no
    · cases no
    next u eq => exact ⟨u,eq,Options.rejected no⟩

end JsProof.Objects.Intl.OptionsProjected
