import ObjectIntlResolvedArray
import ObjectIntlChoiceValue

/-!
GetOption in SupportedLocales. Undefined defaults to "best fit" without
ToString. For a present value, record the exact text returned by
ToString before testing it against the two permitted spellings. The
resolution and the match decision are independent host parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Matcher
open Values (Text)
open Options (Getter Decision ascii validate convert)
open Options.Choice (Input)
open ResolvedRequest (Resolution)
open Filter (Match matcher filter)

def names := ["lookup","best fit"]
def fallback := ascii "best fit"
def prop : Getter := ⟨matcher,true,false⟩
abbrev Store := Heap Unit
def realm (d : Resolution) (v : Value) : Store :=
  ⟨[{},Options.Choice.object,{},prop.literalBag v,{prototype:=some 0},
    {prototype:=some 0},Canonical.output 4 [d.tag]],()⟩

def choose (ops : Strings.Ops Unit) (h : Store) : Option (Outcome Unit Decision) := do
  let (.normal i,h) ← LocaleEntry.prepare (ArrayCallback.Dense.base Options.Coercion.reject) h (.object 3)
    | none
  let (.normal v,h) ← get Options.Coercion.reject h i matcher (.object i) 2 | none
  if v = .undef then return (.normal (.accepted fallback),h)
  convert ops names v h

def complete (d : Resolution) (m : Match) (decision : Decision) (h : Store) :=
  match decision with
  | .accepted s => Canonical.produce 4 (filter m s [d.name]) h
  | .rangeError => some (LocaleEntry.range 5 h)

def run (d : Resolution) (m : Match) (ops : Strings.Ops Unit) (v : Value) :=
  Outcome.after (choose ops (realm d v)) (complete d m)

structure Initial (d : Resolution) (ops : Strings.Ops Unit) (v : Value) : Prop where
  literal : Arrays.literal (some 4) (([d.tag].map Locales.text).map some) =
    some (Canonical.output 4 [d.tag])
  traversal : ResolvedRequest.Traversed d.normalize Options.Coercion.reject ops (realm d v) 6 [d.tag] [d.name]
  prepared : LocaleEntry.prepare (ArrayCallback.Dense.base Options.Coercion.reject) (realm d v) (.object 3) =
    some (.normal 3,realm d v)
  option : Get Options.Coercion.reject (realm d v) 3 matcher (.object 3) 2 (.normal v,realm d v)

theorem initial (d : Resolution) (ops : Strings.Ops Unit) (v : Value) : Initial d ops v := by
  have node : (realm d v).node 6 = some (Canonical.output 4 [d.tag]) := rfl
  exact ⟨rfl,ResolvedRequest.traversed (raw:=[d.tag]) _ _ node
    (by change 1 ≤ Arrays.maxLength; decide) (ResolvedRequest.repeated d.translated 0) (d.values 0),
    rfl,⟨_,.own (o:=prop.literalBag v) rfl (Object.own_put ..),.data⟩⟩

variable {d : Resolution} {ops : Strings.Ops Unit} {v : Value} {t : Text}

theorem present (nonempty : v ≠ .undef)
    (text : Strings.Coerced ops (realm d v) v .string ops.codec.asText (.normal t,realm d v)) :
    choose ops (realm d v) = some (.normal (validate names t),realm d v) := by
  change (if v = .undef then some (.normal (.accepted fallback),realm d v)
    else convert ops names v (realm d v)) = _
  rw [ite_eq_right nonempty,convert,guard,ite_eq_left nonempty]
  have ok : Strings.toText ops (realm d v) v = some (.normal t,realm d v) :=
    Strings.coerce_iff.mpr text
  rw [ok]
  rfl

theorem missing (d : Resolution) (ops : Strings.Ops Unit) :
    choose ops (realm d .undef) = some (.normal (.accepted fallback),realm d .undef) := rfl

end JsProof.Objects.Intl.Matcher
