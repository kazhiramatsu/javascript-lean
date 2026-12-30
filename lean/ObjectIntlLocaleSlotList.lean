import ObjectIntlLocaleSlotCreate

/-!
Specialize ECMA-402 §9.2.1 to dense mixed inputs. An InitializedLocale
slot is chosen before any attempt at coercion, including any exotic
hook. Canonicalization occurs before duplicate detection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Canonical (Tags add admitted admits_iff)
open Locales (text)

abbrev Registry := ObjectId → Option Text

def get (r : Registry) : Value → Option Text
  | .primitive (.text s) => some s
  | .object i => r i
  | _ => none

def collect (r : Registry) (seen : Tags) : List Value → Option Tags
  | [] => some seen
  | v::more => do
    let raw ← get r v
    let x ← read raw
    collect r (add seen x.tag) more

def usingSlots {S : Type} (call : Calls S) (strings : Strings.Ops S) (r : Registry) :
    Canonical.Ops S :=
  {Canonical.plain call strings 0 0 with locale := fun _ i => r i}

def DirectRead (r : Registry) (v : Value) (s : Text) : Prop :=
  ∀ {S} (h : Heap S) (call : Calls S) (strings : Strings.Ops S),
    Canonical.render (usingSlots call strings r) h v = some (.normal s,h)

theorem bypass {r : Registry} {i s} (hit : r i = some s) : DirectRead r (.object i) s := by
  intro S h call strings
  change (match r i with
    | some v => some (Completion.normal v,h)
    | none => Strings.toText strings h (.object i)) = _
  rw [hit]

theorem rendered {r : Registry} {v s x} (ok : get r v = some s)
    (known : Read s x) : DirectRead r v s := by
  cases v with
  | symbol => cases ok
  | object i => exact bypass ok
  | primitive c =>
    cases c with
    | text u =>
      have equ : u = s := Option.some.inj ok
      subst u
      intro S h call strings
      exact Strings.coerce_iff.mpr (primitive strings h known.string)
    | _ => cases ok

inductive Visit (r : Registry) : Tags → List Value → Tags → Prop where
  | done : Visit r seen [] seen
  | duplicate : DirectRead r v s → Read s x → x.tag ∈ seen → Visit r seen vs result →
      Visit r seen (v::vs) result
  | add : DirectRead r v s → Read s x → x.tag ∉ seen → Visit r (seen ++ [x.tag]) vs result →
      Visit r seen (v::vs) result

theorem visited {r vs seen result} (ok : collect r seen vs = some result) :
    Visit r seen vs result := by
  induction vs generalizing seen with
  | nil => cases ok; exact .done
  | cons v vs ih =>
    obtain ⟨s,got,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨x,hit,step⟩ := Assign.bind_some_iff.mp more
    have raw : DirectRead r v s := rendered got (read_ok hit)
    rw [add] at step
    split at step
    · next present => exact .duplicate raw (read_ok hit) (admits_iff.mp present) (ih step)
    · next absent => exact .add raw (read_ok hit) (fun mem => absent (admits_iff.mpr mem)) (ih step)

theorem Visit.distinct {r seen vs result} (ok : Visit r seen vs result)
    (distinct : seen.Nodup) : result.Nodup := by
  induction ok with
  | done => exact distinct
  | duplicate _ _ _ _ ih => exact ih distinct
  | add _ _ missing _ ih => exact ih (Canonical.extend distinct missing)

end JsProof.Objects.Intl.LocaleSlot
