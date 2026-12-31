import ObjectIntlInertKeysRule
import ObjectArrayDenseTrace

/-!
Equality at the service inputs, including locale, numbering system and
date-specific requests. Quantify over a shared environment instead of
choosing an output locale, host time zone or a concrete CLDR pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.InertKeys
open Values (Text)
open Options (ascii)
open CollatorIgnored (Probe probes arrays Table)
open Enumerate (Fields Visible namesOf)

structure Same (date : Bool) (d : Data) (p : Probe) (x : Text) : Prop where
  keys : p.key ≠ ascii "ca" ∧ p.key ≠ ascii "hc"
  result : select d (relevant date p x) = select d {}
  locale : (select d (relevant date p x)).numbering.locale = d.matched
  fields : ∀ expose : Selected → Fields, expose (select d (relevant date p x)) = expose (select d {})
  json : ∀ (expose : Selected → Fields) (serialize : Fields → Text),
    serialize (expose (select d (relevant date p x))) = serialize (expose (select d {}))
  formatted : ∀ (α : Type) (input : α) (format : Selected → α → Text),
    format (select d (relevant date p x)) input = format (select d {}) input
  reads : ∀ h, Numeral.Readback h (select d (relevant date p x)).numbering

theorem same {p : Probe} (ok : acceptable p = true) (d : Data)
    {x : Text} (can : Canonical p x) (date : Bool) : Same date d p x := by
  have stable := retained ok d can date
  exact ⟨unrelated ok,stable,congrArg (fun r => r.numbering.locale) stable,
    fun expose => congrArg expose stable,
    fun expose serialize => congrArg serialize (congrArg expose stable),
    fun _ arg format => congrArg (fun y => format y arg) stable,fun h => Numeral.readback h _⟩

def text (s : Text) := Value.primitive (.text s)
def supported (v : Value) : Bool :=
  match v with
  | .primitive (.text s) => root s
  | _ => false

def active (locales : List Text) (rows : Table) :=
  (!locales.isEmpty && decide (locales.length ≤ Arrays.maxLength) &&
    (locales.map text).all supported) &&
    (!rows.isEmpty && TagOrder.ordinary (arrays 0 rows) &&
      rows.all (fun z => !z.2.isEmpty) && (probes rows).all acceptable)

open ArrayCallback.Dense (buffer executes request events)

structure Valid (date : Bool) (locales : List Text) (rows : Table) : Prop where
  nonempty : locales.isEmpty = false ∧ rows.isEmpty = false
  inner : ∀ z ∈ rows, (!z.2.isEmpty) = true
  outer : ∀ (call : Calls Unit) h i fn,
    h.node i = some (buffer none (locales.map text)) →
    ArrayCallback.Executes (ArrayCallback.Dense.ops call fn supported) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 (locales.map text)⟩
  own : ∀ proto, (TagOrder.table proto (arrays 0 rows)).ownKeys = namesOf (arrays 0 rows) ∧
    Visible (TagOrder.table proto (arrays 0 rows)) (arrays 0 rows)
  cases : ∀ (matcher : Text → Data) l, l ∈ locales → root l = true ∧
    ∀ p ∈ probes rows, ∀ x, Canonical p x → Same date (matcher l) p x

theorem roots {locales : List Text} (ok : (locales.map text).all supported = true) :
    ∀ l ∈ locales, root l = true := by
  intro l inList
  refine (Values.checked_all _ _).mp ok (text l) ?_
  clear ok
  induction inList with
  | head _ => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem valid (date : Bool) {locales rows} (ok : active locales rows = true) :
    Valid date locales rows := by
  rw [active,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨ls,len⟩,all⟩,⟨⟨⟨rs,order⟩,inner⟩,allowed⟩⟩ := ok
  exact ⟨⟨ls,rs⟩,(Values.checked_all _ _).mp inner,
    fun call _ _ fn node => executes call fn node (by rw [List.length_map];exact len) all,
    fun proto => TagOrder.keys proto order,
    fun matcher l mem => ⟨roots all l mem,fun p atP _ can =>
      same ((Values.checked_all _ _).mp allowed p atP) (matcher l) can date⟩⟩





end JsProof.Objects.Intl.InertKeys
