import ObjectIntlKeywordValue
import ObjectIntlLocaleOperand
import ObjectIntlRecord
import ObjectStringCase

/-!
The source can supply an explicit option, an uppercased option,
or no option. Record reads and GetOption conversion precede alias
replacement. Distinguish an absent tag keyword from an empty one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Keyword
open Values (Text)
open Options (field)
open Options.Record (Bag initial fetched)
open Strings.Casing (transform Transformed)
open Language (parts)
open Locales (text)

inductive Supplied where
  | absent
  | literal (x : Text)
  | upper (x : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Supplied.value : Supplied → Option Text
  | .absent => none
  | .literal s => some s
  | .upper s => some (transform .upper s)

def Supplied.Produced : Supplied → Option Text → Prop
  | .absent,x => x = none
  | .literal s,x => x = some s
  | .upper s,x => ∃ t, Transformed .upper s t ∧ x = some t

theorem supplied (x : Supplied) : x.Produced x.value := by
  cases x with
  | upper v => exact ⟨_,Strings.Casing.transform_iff.mp rfl,rfl⟩
  | _ => rfl

def bag (k : Field) (v : Text) : Bag := [(k.name,text v)]

structure ReadOption (k : Field) (v : Text) : Prop where
  property : ∀ call, Get call (initial (bag k v)) 1 (field k.name) (.object 1)
    2 (.normal (text v),initial (bag k v))
  others : ∀ s call, field s ≠ field k.name →
    Get call (initial (bag k v)) 1 (field s) (.object 1) 2 (.normal .undef,initial (bag k v))
  converted : ∀ c h, Strings.Coerced (LocaleOptions.ops c) h (text v) .string c.asText (.normal v,h)
  allowedType : k.kind.Valid v
  normalized : Catalogue.render k.alias v = some (canonical k v)

theorem read {k : Field} {v} (ok : (Strings.allowed v && LocaleOptions.inType v) = true) :
    ReadOption k v := by
  obtain ⟨fits,valid⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,?_,?_,valid_option k valid,renders valid⟩
  · intro call
    have got := fetched (bag k v) k.name call
    rw [Options.Record.read,bag,Options.Record.lookup,ite_eq_left rfl] at got
    exact got
  · intro s call other
    have got := fetched (bag k v) s call
    rw [Options.Record.read,bag,Options.Record.lookup,ite_eq_right other] at got
    exact got
  · intro c h
    refine .value rfl ?_
    change (if Strings.allowed v then some (Completion.normal v) else none) = _
    rw [ite_eq_left fits]

inductive Chosen (k : Field) : Option Text → Option Text → Text → Prop where
  | original : Chosen k (some x) none x
  | override : ReadOption k y → Chosen k pre (some y) (canonical k y)

structure Built (k : Field) (raw : Text) (opt : Supplied) (e : Entry) : Prop where
  rawString : Strings.allowed raw = true
  grammar : Language.Necessary raw
  base : e.base = (parts raw).1
  language : e.base ∈ bases
  actual : opt.Produced opt.value
  resolved : ∃ prior, Extension k (parts raw).2 prior ∧ Chosen k prior opt.value e.value

theorem built {k : Field} {raw} {opt : Supplied} {e} (ok : make k raw opt.value = some e) :
    Built k raw opt e := by
  rw [make] at ok
  cases allow : permitted raw with
  | false => rw [allow] at ok; cases ok
  | true =>
    rw [allow] at ok
    rw [permitted,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at allow
    obtain ⟨old,parsed,ok⟩ := Assign.bind_some_iff.mp
      (show (extension k (parts raw).2).bind (fun x =>
        (applyOption k x opt.value).bind fun y => some (Entry.mk (parts raw).1 y)) = some e from ok)
    obtain ⟨name,option,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    refine ⟨allow.1.1,Canonical.envelope allow.1.2,rfl,Canonical.admits allow.2,
      supplied opt,old,extension_ok parsed,?_⟩
    cases value : opt.value with
    | none =>
      rw [value,applyOption] at option
      exact option.symm ▸ Chosen.original
    | some y =>
      rw [value,applyOption] at option
      split at option
      next accepted => cases option; exact .override (read accepted)
      next => cases option

end JsProof.Objects.Intl.Keyword
