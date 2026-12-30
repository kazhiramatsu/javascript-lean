import ObjectIntlLocaleOperand
import ObjectIntlLanguageEntry

/-!
The candidate bag is a one-property ordinary object. All preceding
GetOption reads must yield undefined. Their defaults come from the
already well-formed base tag or from the absent keyword. An extra region
property is allowed only after the language override, which fails first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOptions
open Options (literal_data ReadTo keys field select)

def silent := Options.Coercion.reject
def schedule := keys .locale
def oldSchedule := ["language","script","region","calendar","collation","firstDayOfWeek",
  "hourCycle","caseFirst","numeric","numberingSystem"].map field

def check (c : Strings.Codec) (k : Kind) (v : Value) :=
  match simple c v with
  | some (.normal s) => !k.admits s
  | _ => false

def finish (c : Strings.Codec) (k : Kind) (proto : ObjectId) (v : Value) (h : Store)
    : Option (Outcome Unit Value) := do
  guard (v ≠ .undef)
  let x ← Strings.toText (ops c) h v
  x.bind fun s t => if k.admits s then none else some (LocaleEntry.range proto t)

structure Refused (c : Strings.Codec) (k : Kind) (v : Value) (o : Object) (ks : List Key) : Prop where
  order : ReadTo .locale silent (home o) 5 k.key v ks
  text : ∃ s, Strings.Coerced (ops c) (home o) v .string c.asText (.normal s,home o) ∧ ¬ k.Valid s
  continuation : ∀ proto,
    select .locale silent 5 k.key (finish c k proto) ks (home o) = some (LocaleEntry.range proto (home o))

variable {c : Strings.Codec} {k : Kind} {v : Value} {o : Object} {ks : List Key}

theorem refused (path : ReadTo .locale silent (home o) 5 k.key v ks)
    (bad : check c k v = true) : Refused c k v o ks := by
  unfold check at bad
  split at bad
  next s rendered =>
    rw [Bool.not_eq_true'] at bad
    have denied := bad
    obtain ⟨given,converted⟩ := decoded rendered o
    have shown : Strings.toText (ops c) (home o) v = some (.normal s,home o) :=
      Strings.coerce_iff.mpr converted
    refine ⟨path,⟨s,converted,Kind.excludes denied⟩,?_⟩
    intro proto
    rw [path.select_eq,finish,guard,ite_eq_left given,shown]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [denied]; rfl
  next => cases bad

def bag (k : Kind) (v : Value) := k.target.literalBag v

theorem literal (bad : check c k v = true) : Refused c k v (bag k v) schedule :=
  refused ((literal_data k.target v).read rfl rfl (reached k) silent) bad

theorem previous (other : k ≠ .variants) (bad : check c k v = true) :
    Refused c k v (bag k v) oldSchedule := by
  have ok : k.target.reached .locale oldSchedule = true := by
    cases k <;> first | rfl | contradiction
  exact refused ((literal_data k.target v).read rfl rfl ok silent) bad

theorem unobserved (region : Value) (bad : check c .language v = true) :
    Refused c .language v ((bag .language v).put Kind.region.key (.fresh region)) schedule := by
  have diff : Kind.language.key ≠ Kind.region.key := by decide
  have read := Object.own_put_other (bag .language v) diff (.fresh region)
  have found : ((bag .language v).put Kind.region.key (.fresh region)).own Kind.language.key =
      some (.fresh v) := read.trans (Object.own_put ..)
  exact refused (.here ⟨_,.own rfl found,.data⟩) bad

end JsProof.Objects.Intl.LocaleOptions
