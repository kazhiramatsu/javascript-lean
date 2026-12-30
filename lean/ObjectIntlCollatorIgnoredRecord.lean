import ObjectIntlCollatorIgnored

/-!
The resolved table uses the standard order including the two optional
fields. Equality transports any pure serialization of that table. The
full names of the program's property-value table are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorIgnored
open Values (Text)
open Options (ascii)
open CollatorKeys
open Enumerate (Fields Visible namesOf)
open CollatorRequested (Base)

theorem unrelated {p : Probe} (ok : p.allowed = true) :
    p.key ≠ ascii "kn" ∧ p.key ≠ ascii "kf" := by
  obtain ⟨k,v⟩ := p
  change k ≠ ascii "kn" ∧ k ≠ ascii "kf"
  refine ⟨?_,?_⟩ <;> intro eq <;> subst k <;>
    rw [Probe.allowed,Bool.and_eq_true] at ok <;> cases ok.2

def Context.fallback (c : Context) (a : Axis) :=
  (c.data.result .sort c.base.tag a none none).value.value

def Context.exposed (c : Context) (a : Axis) : Fields :=
  if a.visible c.fields then [(ascii a.name,c.fallback a)] else []

def Context.record (c : Context) (ext : Option Text) : Fields :=
  [(ascii "locale",Locales.text (c.out ext).locale),
   (ascii "usage",Locales.text (ascii "sort")),
   (ascii "sensitivity",Locales.text (ascii "variant")),
   (ascii "ignorePunctuation",Preference.flag c.punct),
   (ascii "collation",(c.out ext).value.value)] ++ c.exposed .kn ++ c.exposed .kf

structure Same (c : Context) (p : Probe) : Prop where
  kn : p.key ≠ ascii "kn"
  kf : p.key ≠ ascii "kf"
  locale : (c.out p.request).locale = c.base.tag
  fields : c.record p.request = c.record none
  json : ∀ serialize : Fields → Text, serialize (c.record p.request) = serialize (c.record none)
  get : ∀ h, Readback h c.fields .co (c.out p.request)

theorem same {p : Probe} (ok : p.allowed = true) (c : Context) : Same c p := by
  have stable := dropped ok c
  have fields : c.record p.request = c.record none := by
    rw [Context.record,stable];rfl
  exact ⟨(unrelated ok).1,(unrelated ok).2,congrArg Answer.locale (stable.trans (noExtension c)),
    fields,fun f => congrArg f fields,fun h => readback _ _ _ _⟩

abbrev Table := List (Text × List Text)
def probes (rows : Table) : List Probe := rows.flatMap fun kv => kv.2.map (Probe.mk kv.1)

def arrays : Nat → Table → Fields
  | _,[] => []
  | i,(k,_)::t => (k,.object i)::arrays (i+1) t

def Valid (rows : Table) := TagOrder.ordinary (arrays 0 rows) &&
  (probes rows).all Probe.allowed

structure TableOrder (p : Option ObjectId) (rows : Table) : Prop where
  keys : (TagOrder.table p (arrays 0 rows)).ownKeys = namesOf (arrays 0 rows)
  fields : Visible (TagOrder.table p (arrays 0 rows)) (arrays 0 rows)
  values : ∀ x ∈ probes rows, x.allowed = true

theorem ordered {rows} (ok : Valid rows = true) (proto : Option ObjectId) :
    TableOrder proto rows := by
  rw [Valid,Bool.and_eq_true] at ok
  obtain ⟨keys,visible⟩ := TagOrder.keys proto ok.1
  exact ⟨keys,visible,(Values.checked_all _ _).mp ok.2⟩

end JsProof.Objects.Intl.CollatorIgnored
