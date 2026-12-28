import Test262TemporalInfinityData

/-!
Prepare the numeric argument for the test. The direct path has
no helper allocation. The observed path has a separate log and
a fresh pair of accessor functions for each assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

open NumberHook (Hook Log Base)

inductive Probe (r : Realm) (sym : SymbolId) (k : Part) (sign : Sign) (w : World S) :
    Bool → V → World S → Prop where
  | direct : Probe r sym k sign w false (.primitive (.number sign.number)) w
  | object {q : Hook} {u} : NumberHook.Installed q w u →
      q.label = ascii k.name → q.result = sign.number → q.proto = r.objectProto → q.symbol = sym →
      Probe r sym k sign w true (.object q.receiver) u

inductive Convert (sym : SymbolId) (k : Part) (sign : Sign) (w : World S) :
    V → World S → Log → Prop where
  | direct : Convert sym k sign w (.primitive (.number sign.number)) w []
  | object {q : Hook} {t events} : NumberHook.Ready q w → q.symbol = sym →
      q.label = ascii k.name → q.result = sign.number →
      NumberHook.Observed q w [] t events → Convert sym k sign w (.object q.receiver) t events

def expected (k : Part) (monitor : Bool) : Log :=
  if monitor then [.read (ascii k.name),.call (ascii k.name)] else []

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part} {u : World S} {sym : SymbolId} {sign : Sign} {monitor : Bool}

theorem probe (k : Part) (sign : Sign) (base : Base w r.objectProto sym) (monitor : Bool) :
    ∃ x t, Probe r sym k sign w monitor x t ∧ w.extendsHeap t := by
  cases monitor with
  | false => exact ⟨_,_,.direct,World.unchanged _⟩
  | true =>
    have made := NumberHook.installed base (ascii k.name) sign.number
    exact ⟨_,_,.object made rfl rfl rfl rfl,made.kept⟩

theorem convert (p : Probe r sym k sign w monitor v u) (e : u.extendsHeap t) :
    ∃ z, Convert sym k sign t v z (expected k monitor) ∧ t.extendsHeap z := by
  cases p with
  | direct => exact ⟨_,.direct,World.unchanged _⟩
  | @object q u installed name result _ symbol =>
    have ready := installed.read.preserved e
    have eq : [] ++ NumberHook.events q = expected k true := by
      rw [NumberHook.events,name]; rfl
    have observe := NumberHook.observed ready []
    rw [eq] at observe
    exact ⟨_,.object ready symbol name result observe,World.push_preserves _ _ _⟩

theorem Convert.exact {log} (c : Convert sym k sign w v t log) :
    sign.number.finiteUnits = none ∧
    (log = [] ∨ log = [.read (ascii k.name),.call (ascii k.name)]) := by
  refine ⟨sign.notFinite,?_⟩
  cases c with
  | direct => exact .inl rfl
  | object ready _ label _ obs =>
    have eq := (NumberHook.exactLog ready obs).1
    rw [NumberHook.events,label] at eq
    exact .inr eq

end JsProof.Test262.TemporalInfinity
