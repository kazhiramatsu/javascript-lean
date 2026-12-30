import ObjectIntlLanguageEntry
import Test262IntlLocaleGetterOrderRead
import Test262IntlLocaleGetterOrderRun

/-!
The assertion follows from 20 ordered events. The alternative scan skipping variants produces 18 events. This is a kernel-only check for runtimes that do not implement that option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleGetterOrder
open Values Objects


open Intl.LocaleGetterOrder (order earlier)
open Intl.Options (ascii)
open IntlConstruction (ctor)

def proceed (ops : ArraySearch.Ops State) (ks : List Intl.LocaleGetterOrder.Slot) :
    Intl.LocaleConvert.Next State Log := fun _ s args h => do
  let [.object i] := args | none
  let (.normal target,t) ← Intl.LocaleEntry.prepare ops h (.object i) | none
  let _ ← Intl.Canonical.collect [] [s]
  let u ← Intl.LocaleGetterOrder.scan getter strings target ks t
  return (.normal u.extra.entries,u)

def Invocation (ks : List Intl.LocaleGetterOrder.Slot) (p : Log) :=
  ∀ ops, ∃ t, Intl.LocaleConvert.construct props fallback ctor strings (fun _ => none)
    tag [.object bag] initial (proceed ops ks) = some (.normal p,t)

theorem invocation {ks p} (done : Executed ks p) : Invocation ks p := by
  intro ops
  obtain ⟨t,result,_,entries,_⟩ := done.visited
  refine ⟨t,?_⟩
  rw [begins]
  change (run ks).bind (fun u => some (Objects.Completion.normal u.extra.entries,u)) = _
  rw [result,← entries]
  rfl

def verify (p : Program) := decide (expected order = p)

structure Passed (p : Program) : Prop where
  constructor : IntlConstruction.Selected .locale (IntlConstruction.initial .locale)
  tagRead : ∀ A (k : Intl.LocaleConvert.Next State A),
    Intl.LocaleConvert.construct props fallback ctor strings (fun _ => none)
      tag [.object bag] initial k = k initial.nodes.length (ascii "en") [.object bag] start
  canonical : Intl.Canonical.collect [] [ascii "en"] = some [ascii "en"]
  schedule : order.map Intl.LocaleGetterOrder.Slot.name = Intl.Options.names .locale
  actual : Invocation order p
  compared : Executed order p
  alternative : Invocation earlier (expected earlier)
  prior : Executed earlier (expected earlier)
  mismatch : (expected earlier).length + 2 = p.length

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  subst p
  exact ⟨IntlConstruction.selected (by kernel_rfl),begins,tag_is_valid,
    Intl.LocaleGetterOrder.order_agrees,invocation modern,modern,invocation without_variants,without_variants,fewer.symm⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlLocaleGetterOrder
