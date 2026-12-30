import ObjectIntlTagOrderKeys

/-!
Singleton blocks are sorted before the opaque private-use tail. A Unicode
extension sorts attributes and coalesces keys before the chosen alias
table is applied. A user of this module must restrict each data operation
to the locale profiles where the relevant aliases have been checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Options (ascii)
open LocaleOptions (typePart)

structure Rules where
  keyword : Text → Parts → Option Parts
  transformed : Parts → Option Parts := fun _ => none

def spelling (rules : Rules) (x : Keyword) := do
  let items ← rules.keyword x.name x.values
  guard (items.all typePart)
  return x.name::items

def encode (rules : Rules) : List Keyword → Option Parts
  | [] => some []
  | k::ks => do
    let current ← spelling rules k
    let rest ← encode rules ks
    return current ++ rest

inductive Encoded (rules : Rules) : List Keyword → Parts → Prop where
  | done : Encoded rules [] []
  | step : spelling rules k = some startField → Encoded rules ks rest →
      Encoded rules (k::ks) (startField ++ rest)

theorem encoded {rules keys ws} (ok : encode rules keys = some ws) : Encoded rules keys ws := by
  induction keys generalizing ws with
  | nil => cases ok;exact .done
  | cons k ks ih =>
    rw [encode] at ok
    obtain ⟨v,current,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,more,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .step current (ih more)

def renderUnicode (rules : Rules) (xs : Parts) : Option Parts := do
  let u ← unicode xs
  let fields ← encode rules u.sorted.keywords
  return u.sorted.attributes ++ fields

structure Unicode.Rendered (rules : Rules) (xs result : Parts) : Prop where
  components : ∃ u fields, Unicode.Read xs u ∧
    Normal id u.attributes u.sorted.attributes ∧
    Normal Keyword.name u.keywords u.sorted.keywords ∧
    Encoded rules u.sorted.keywords fields ∧
    result = u.sorted.attributes ++ fields

theorem rendered {rules xs result} (ok : renderUnicode rules xs = some result) :
    Unicode.Rendered rules xs result := by
  obtain ⟨u,source,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fields,body,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨_,_,read source,u.canonical.1,u.canonical.2.1,encoded body,rfl⟩

def block (rules : Rules) (k : Text) (xs : Parts) :=
  if k = ascii "u" then renderUnicode rules xs
  else if k = ascii "a" then some xs
  else if k = ascii "t" then rules.transformed xs
  else none

inductive Block (rules : Rules) : Text → Parts → Parts → Prop where
  | unicode : Unicode.Rendered rules raw result → Block rules (ascii "u") raw result
  | other : Block rules (ascii "a") raw raw
  | transform : rules.transformed raw = some result → Block rules (ascii "t") raw result

theorem blocked {rules k raw result} (ok : block rules k raw = some result) :
    Block rules k raw result := by
  unfold block at ok
  split at ok
  next eq => subst k;exact .unicode (rendered ok)
  next =>
    split at ok
    next eq => subst k;cases ok; exact .other
    next =>
      split at ok
      next eq => subst k;exact .transform ok
      next => cases ok

structure Rest where
  blocks : List Keyword
  privateUse : Parts

def Rest.render (r : Rest) :=
  (sort Keyword.name r.blocks).flatMap Keyword.words ++ r.privateUse

def sections (rules : Rules) : Nat → Parts → Option Rest
  | _,[] => some ⟨[],[]⟩
  | 0,_ => none
  | n+1,k::ks => do
    if k = ascii "x" then
      guard (ks ≠ [] ∧ ks.all Language.part = true)
      return ⟨[],k::ks⟩
    let (raw,tail) := span Language.field ks
    guard (raw ≠ [])
    let changed ← block rules k raw
    let after ← sections rules n tail
    guard (!Canonical.admitted k (after.blocks.map Keyword.name))
    return ⟨⟨k,changed⟩::after.blocks,after.privateUse⟩

inductive Sections (rules : Rules) : Parts → Rest → Prop where
  | nil : Sections rules [] ⟨[],[]⟩
  | opaque : xs ≠ [] → xs.all Language.part = true →
      Sections rules (ascii "x"::xs) ⟨[],ascii "x"::xs⟩
  | more : Segment Language.field xs raw tail → raw ≠ [] →
      Block rules k raw changed → Sections rules tail after →
      k ∉ after.blocks.map Keyword.name →
      Sections rules (k::xs) ⟨⟨k,changed⟩::after.blocks,after.privateUse⟩

theorem privateUse {xs rules n} (ok : xs ≠ [] ∧ xs.all Language.part = true) :
    sections rules (n+1) (ascii "x"::xs) = some ⟨[],ascii "x"::xs⟩ := by
  rw [sections,ite_eq_left rfl,show guard (xs ≠ [] ∧ xs.all Language.part = true) = (some () : Option Unit) from ite_eq_left ok]
  rfl

end JsProof.Objects.Intl.TagOrder
