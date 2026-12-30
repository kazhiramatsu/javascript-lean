import ObjectIntlTagAliasInvoke

/-!
The permissive Language.Tail envelope does not rule out a digit as the
second unit of a key. Isolate the compulsory Unicode extension payload and
disprove every derivation, without equating a partial parser failure to an
invalid language tag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagAlias
open Values (Text)
open TagOrder (Parts Unicode ukey)
open LocaleOptions (typePart)
open Options (ascii)

theorem impossible {k : Text} (a : typePart k = false) (b : ukey k = false) :
    ¬ ∃ u, Unicode.Read [k] u := by
  rintro ⟨⟨attr,keys⟩,proof⟩
  obtain ⟨rest,split,fields⟩ := proof.split
  have join := split.join
  have valid := split.valid
  cases attr with
  | nil =>
    change rest = [k] at join
    subst rest
    cases fields with
    | more yes _ _ => rw [b] at yes;cases yes
  | cons x xs =>
    change x::(xs++rest) = [k] at join
    have first := (List.cons.inj join).1
    subst x
    change (k::xs).all typePart = true at valid
    rw [List.all_cons,a] at valid
    cases valid

def malformed (s : Text) : Bool :=
  match (Language.parts s).2 with
  | [[117],k] => Strings.allowed s && Language.field k && !typePart k && !ukey k
  | _ => false

structure Invalid (s : Text) : Prop where
  literal : Strings.allowed s = true
  cut : ∃ k, (Language.parts s).2 = [ascii "u",k] ∧ Language.field k = true ∧
    ¬ ∃ u, Unicode.Read [k] u

theorem invalid {s : Text} (bad : malformed s = true) : Invalid s := by
  unfold malformed at bad
  split at bad
  next k eq =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',Bool.not_eq_true'] at bad
    exact ⟨bad.1.1.1,_,eq,bad.1.1.2,impossible bad.1.2 bad.2⟩
  next => cases bad

def resolve (r : TagOrder.Rules) (s : Text) : Option Verdict :=
  if malformed s then some .range else (TagOrder.canonical r s).map Verdict.name

structure Failed (r : TagOrder.Rules) (s : Text) : Prop where
  violation : Invalid s
  method : Invoked (resolve r) s .range

theorem failed (r) {s : Text} (bad : malformed s = true) : Failed r s :=
  ⟨invalid bad,invoked (invalid bad).literal (by rw [resolve,bad]; rfl)⟩

structure Succeeded (r : TagOrder.Rules) (s answer : Text) : Prop where
  normalized : TagOrder.Canonical r s answer
  invoked : Invoked (resolve r) s (.name answer)
  returned : TagOrder.ListResult answer

theorem succeeded {r s answer} (ok : resolve r s = some (.name answer)) :
    Succeeded r s answer := by
  have ordinary := ok
  rw [resolve] at ordinary
  split at ordinary
  next => cases ordinary
  next =>
    cases eq : TagOrder.canonical r s with
    | none => rw [eq] at ordinary; cases ordinary
    | some tag =>
      rw [eq] at ordinary; cases ordinary
      have canon := TagOrder.canonicalized eq
      exact ⟨canon,invoked canon.string ok,TagOrder.one _⟩

end JsProof.Objects.Intl.TagAlias
