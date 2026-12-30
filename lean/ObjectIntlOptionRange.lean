import ObjectIntlOptionGate
import ObjectIntlOptionMethods

/-!
GetOption range failures. For primitive values only, the actual string
coercion has no object effects. Its result is tested against the complete
set of string choices. The supportedLocalesOf route must use FilterLocales
even when the requested list is empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Range
open Values (Text)

def codec : Strings.Codec where
  number n := if n = .ofNat 1 then some [49] else none
  big _ := none
  parse _ := none

def ops : Strings.Ops Unit :=
  {Coercion.ops 0 with codec:=codec}

def invalid (choices : List String) (v : Value) :=
  if v = .undef then false else
    match codec.asText v with
    | some (.normal t) => decide (validate choices t = .rangeError)
    | _ => false

def test (site : Site) (x : Getter) (vs : List Value) : Bool :=
  match site.choices x.name with
  | none => false
  | some choices => x.newEntry && x.reached site.owner site.schedule &&
      vs.all (invalid choices)

abbrev Store := Heap Unit

def selectText (site : Site) (k : Key) (i : ObjectId) (h : Store) :=
  site.choices k |>.bind fun choices =>
    select site.owner Coercion.reject i k (convert ops choices) site.schedule h

structure Rejected (site : Site) (x : Getter) (choices : List String)
    (v : Value) (h : Store) (i : ObjectId) : Prop where
  options : ∀ box, site.prepare box h (.object i) = some ⟨.normal i,h,[]⟩
  reads : ReadTo site.owner Coercion.reject h i x.name v site.schedule
  different : ∃ u, Strings.Coerced ops h v .string codec.asText (.normal u,h) ∧
    ∀ c ∈ choices, ascii c ≠ u
  ran : selectText site x.name i h = some (.normal .rangeError,h)

variable {site : Site} {x : Getter} {choices : List String} {v : Value}
  {h : Store} {i : ObjectId} {o : Object} {vs : List Value}

theorem outside (bad : invalid choices v = true) :
    v ≠ .undef ∧ ∃ t, codec.asText v = some (.normal t) ∧ validate choices t = .rangeError := by
  unfold invalid at bad
  split at bad
  · cases bad
  next ne =>
    refine ⟨ne,?_⟩
    split at bad
    next t text => exact ⟨t,text,of_decide_eq_true bad⟩
    next => cases bad

theorem direct (eval : codec.asText v = some (.normal t)) :
    Strings.Coerced ops h v .string codec.asText (.normal t,h) := by
  cases v with
  | primitive d => exact .value (x:=.primitive d) rfl eval
  | symbol | object => cases eval

theorem rejected_value (ok : site.choices x.name = some choices)
    (live : x.reached site.owner site.schedule = true) (bad : invalid choices v = true)
    (bag : h.node i = some o) (quiet : h.node 0 = some {}) (d : Data x o v) :
    Rejected site x choices v h i := by
  have read := d.read bag quiet live Coercion.reject
  obtain ⟨ne,u,converted,no⟩ := outside bad
  have text : Strings.toText ops h v = some (.normal u,h) := Strings.coerce_iff.mpr (direct converted)
  refine ⟨fun box => Site.object _ box _ _,read,⟨u,direct converted,rejected no⟩,?_⟩
  rw [selectText,ok]
  change select site.owner Coercion.reject i x.name (convert ops choices) site.schedule h = _
  rw [read.select_eq,convert,guard,ite_eq_left ne,text]
  change some (Completion.normal (validate choices u),h) = _
  rw [no]

def Denied (site : Site) (x : Getter) (vs : List Value) :=
  ∃ choices, site.choices x.name = some choices ∧ x.newEntry = true ∧
  ∀ v ∈ vs, ∀ (h : Store), h.node 0 = some {} →
    Rejected site x choices v (h.allocate (x.literalBag v)).2 h.nodes.length

theorem denied (ok : test site x vs = true) : Denied site x vs := by
  rw [test] at ok
  split at ok
  next => cases ok
  next choices yes =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    refine ⟨choices,yes,ok.1.1,?_⟩
    intro v mem h quiet
    have outside := (Values.checked_all _ _).mp ok.2 v mem
    exact rejected_value yes ok.1.2 outside (Heap.node_allocate h _)
      (Heap.allocate_preserves quiet _) (literal_data x _)

end JsProof.Objects.Intl.Options.Range
