import Test262TemporalAccessorRead

/-!
The receiver selects the slot. Compare the result, including its type,
against the source operands before authorizing the full Script.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessor
open Objects Objects.Temporal
open Projection (Scalar)
open Objects.Temporal.Options (ascii)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key str)
open Values (Text Number)

def names : List Row → List Key
  | [] => []
  | r::rs => match r.binding with
    | none => names rs
    | some x => key x :: names rs

def typeOK (r : Row) : Bool :=
  match r.typeTest with
  | none => true
  | some name => r.binding.isSome && decide (name = ascii r.expected.typeName)

def Row.ok (s : Site) (r : Row) : Bool :=
  decide (r.site = s) && r.expected.safe && typeOK r &&
    match r.input.evaluate with
    | some v => decide (Projection.read v s.field = some r.expected)
    | none => false

def check (p : Program) : Bool :=
  TemporalGetter.registered p.site.field (TemporalAPI.getters p.site.family.name) &&
    decide (names p.rows).Nodup && p.rows.all (Row.ok p.site)

structure Valid (s : Site) (r : Row) : Prop where
  same : r.site = s
  exact : r.expected.Exact
  kind : typeOK r = true
  read : ∃ v, Converted r.input v ∧ Projection.read v s.field = some r.expected

structure Checked (p : Program) : Prop where
  listed : p.site.field ∈ TemporalAPI.getters p.site.family.name
  distinct : (names p.rows).Nodup
  cases : ∀ r, r ∈ p.rows → Valid p.site r

theorem valid {s : Site} {r : Row} (ok : r.ok s = true) : Valid s r := by
  simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨site,safe⟩,kind⟩,observed⟩ := ok
  refine ⟨site,Scalar.exact safe,kind,?_⟩
  cases e : r.input.evaluate with
  | none => rw [e] at observed; cases observed
  | some v =>
    rw [e] at observed
    exact ⟨v,converted e,of_decide_eq_true observed⟩

theorem all_valid {s : Site} {rs : List Row} (ok : rs.all (Row.ok s) = true) :
    ∀ r, r ∈ rs → Valid s r := by
  induction rs with
  | nil => intro _ h; cases h
  | cons a rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro r h
    cases h with
    | head => exact valid ok.1
    | tail _ m => exact ih ok.2 _ m

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨TemporalGetter.member ok.1.1,ok.1.2,all_valid ok.2⟩

theorem type_name (x : Scalar) (calls : IntrinsicType.Callability) :
    IntrinsicType.typeOf calls x.value = str x.typeName := by cases x <;> rfl

end JsProof.Test262.TemporalAccessor
