import ObjectIntlNumberRebuildJoin
import ObjectIntlNumberRebuildOptions

/-!
ECMA-402 §§16.3, 16.5. The bound formatter and formatToParts operate on
the same initialized receiver with the same primitive value. The omitted
operand is undefined at both calls, hence not-a-number. Abstract all
locale-dependent partition choices behind one stable implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberRebuild
open Sign (Parts)
open Bound (getter Fallback State create)
open Values (Number Text)

inductive Amount where
  | nan
  | decimal (x : Round.Decimal)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Data where
  euroDigits : Nat
  resolve : List Text → Format.Resolved
  partition : Format.Resolved → Config → Digits.Parts → Amount → Parts
  length : ∀ l c p x, (partition l c p x).length ≤ Arrays.maxLength
  fits : ∀ l c p x, (formatted (partition l c p x)).length ≤ 9007199254740991

def Data.parts (d : Data) (l : Locale) (c : Config) (x : Amount) :=
  d.partition (d.resolve l.order) c (c.slots d.euroDigits) x

def Data.output (d : Data) (l : Locale) (c : Config) (x : Amount) :=
  formatted (d.parts l c x)

def Shared (proto functionProto : ObjectId) (h : State) : Prop :=
  let (i,a) := create .number proto h
  h.node i = none ∧ a.extra.instances i = some ⟨.number,none⟩ ∧
  ∀ (mode : Bool) (fallback : Fallback),
    ∃ f t, getter .number functionProto mode fallback (.object i) a = (.normal (.object f),t) ∧
      a.node f = none ∧ t.extra.captures f = some (.number,i) ∧
      Bound.brand t i Bound.Service.number.name = true

theorem shared (proto functionProto : ObjectId) (h : State) :
    Shared proto functionProto h := by
  obtain ⟨fresh,_,hit⟩ := Bound.created .number proto h
  obtain ⟨new,_,cached,stored,_⟩ :=
    Bound.remembered .number functionProto (create .number proto h).1 (create .number proto h).2
  exact ⟨fresh,hit,fun mode fallback => ⟨_,_,Bound.first hit _ mode fallback,new,stored,
    Bound.initialized cached⟩⟩

structure Equal (d : Data) (l : Locale) (c : Config) (x : Amount) : Prop where
  locales : Listed l
  options : Initialized c d.euroDigits
  walk : ∀ {h : State} (call : Calls Bound.Data) {i : ObjectId}, h.node 0 = some {} →
    h.node i = some c.bag → Digits.Access.Walk call h i c.bag (Options.names .number)
  receiver : ∀ proto functionProto h, Shared proto functionProto h
  complete : ∀ call fn, ∃ t o, Reduced (d.parts l c x) call fn t o ∧
    ArrayJoin.Executes (DateFraction.join o (heap (d.parts l c x)).nodes.length) t
      (.object (heap (d.parts l c x)).nodes.length) (DatePlain.text [])
      (.normal (d.output l c x),t) (d.parts l c x).length

theorem equal (d l c x) : Equal d l c x := by
  refine ⟨listed l,initialized c _,?_,shared,?_⟩
  · intro h call i root node
    rw [Config.bag] at node ⊢
    split at node
    next eq => rw [ite_eq_left eq];exact Format.empty call node _
    next ne => rw [ite_eq_right ne];exact Digits.Access.walk call root node (Digits.Access.plain _) _
  intro call fn
  obtain ⟨t,o,built⟩ := reduced (ps:=d.parts l c x) (d.length ..) (d.fits ..) call fn
  exact ⟨t,o,built,built.result⟩

end JsProof.Objects.Intl.NumberRebuild
