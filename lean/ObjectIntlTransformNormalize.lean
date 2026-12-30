import ObjectIntlTransformBody
import ObjectIntlTagAliasData

/-!
Apply Annex C to the embedded language, preserving lowercase before the
field sequence. Transform values stay nonempty even when the spelling is
true. The helper processes already-ordered fields in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts Keyword guarded)
open Options (ascii)
open LanguageId (Entry)

def replace (e : Entry) : Entry :=
  let raw := if e.language = ascii "iw" then {e with language:=ascii "he"} else e
  let current := TagOrder.canonicalBase raw
  {current with tail:= TagOrder.sort id current.tail}

def start : Option Entry → Option Parts
  | none => some []
  | some e => if TagOrder.stable (replace e) then some (leading (some (replace e))) else none

def values (k : Text) (vs : Parts) : Option Parts := do
  if k = ascii "m0" then
    if vs = [ascii "names"] then return [ascii "prprname"]
    if vs = [ascii "din"] ∨ vs = [ascii "true"] ∨ vs = [ascii "prprname"] then return vs
  if k = ascii "k0" ∧ vs = [ascii "qwertz"] then return vs
  if k = ascii "d0" ∧ vs = [ascii "ascii"] then return vs
  if k = ascii "i0" ∧ vs = [ascii "handwrit"] then return vs
  if k = ascii "s0" ∧ vs = [ascii "accents",ascii "publish"] then return vs
  none

def encode : List Keyword → Option Parts
  | [] => some []
  | k::ks => do
    let data ← values k.name k.values
    guard (data ≠ [] ∧ data.all LocaleOptions.typePart = true)
    let later ← encode ks
    return k.name::(data ++ later)

inductive Encoded : List Keyword → Parts → Prop where
  | done : Encoded [] []
  | step {k : Keyword} : values k.name k.values = some data →
      data ≠ [] → data.all LocaleOptions.typePart = true →
      Encoded ks later → Encoded (k::ks) (k.name::(data ++ later))

theorem encoded {ks answer} (ok : encode ks = some answer) : Encoded ks answer := by
  induction ks generalizing answer with
  | nil => cases ok;exact .done
  | cons k ks ih =>
    rw [encode] at ok
    obtain ⟨data,alias,body⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨good,rest⟩ := guarded body
    obtain ⟨later,more,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .step alias good.1 good.2 (ih more)

def ordered (service : Bool) (ks : List Keyword) :=
  if service then TagOrder.sort Keyword.name ks else ks

def render (service : Bool) (xs : Parts) := do
  let body ← parse xs
  let stem ← start body.root
  let result ← encode (ordered service body.fields)
  return stem ++ result

structure Rendered (service : Bool) (xs result : Parts) : Prop where
  proof : ∃ body stem rest, Parsed xs body ∧ start body.root = some stem ∧
    (service = true → TagOrder.Normal Keyword.name body.fields (ordered service body.fields)) ∧
    Encoded (ordered service body.fields) rest ∧ result = stem ++ rest

theorem rendered {service xs result} (ok : render service xs = some result) :
    Rendered service xs result := by
  obtain ⟨body,input,after⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨stem,source,rest⟩ := Assign.bind_some_iff.mp after
  obtain ⟨tail,done,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨body,stem,tail,parsed input,source,(fun h => h ▸ TagOrder.normal ..),encoded done,rfl⟩

def rules (service : Bool) : TagOrder.Rules where
  keyword := fun _ _ => none
  transformed := render service

theorem keeps_true :
    values (ascii "m0") [ascii "true"] = some [ascii "true"] ∧
    TagAlias.unit .cldr48 (ascii "ka") (ascii "true") = some [] := by
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.Transform
