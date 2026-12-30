import Test262LanguageWordsCells

/-!
Projected global declaration instantiation precedes assignment. Each step
uses the existing descriptor operations. The list can contain duplicate
names and existing writable, enumerable, nonconfigurable var properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WordTable
open JsProof.Objects
open Directive (key number)
open TopLevel (varProperty)

def Existing (o : Object) (x : String) :=
  ∃ v, o.own (key x) = some (varProperty v)

def Suitable (o : Object) (xs : List String) :=
  o.extensible = true ∧
  ∀ x ∈ xs, o.own (key x) = none ∨ Existing o x

def Ready (o : Object) (xs : List String) := ∀ x ∈ xs, Existing o x
def Preserves (a b : Object) :=
  ∀ k d, a.own k = some d → b.own k = some d

inductive Declared : Object → List String → Object → Prop where
  | done : Declared o [] o
  | next : LexicalDynamic.declare o (key x) false = some t →
      Declared t xs u → Declared o (x::xs) u

inductive Assigned (v : Objects.Value) : Object → List String → Object → Prop where
  | done : Assigned v o [] o
  | next : LexicalDynamic.put o (key x) v = some t →
      Assigned v t xs u → Assigned v o (x::xs) u

def Known (o : Object) (xs : List String) (v : Objects.Value) :=
  ∀ x ∈ xs, o.own (key x) = some (varProperty v)

theorem one {o : Object} {xs : List String} (ok : Suitable o (x :: xs)) :
    ∃ t, LexicalDynamic.declare o (key x) false = some t ∧
      Suitable t xs ∧ Existing t x ∧ Preserves o t := by
  obtain ⟨ext,slots⟩ := ok
  cases slots x (.head _) with
  | inr had =>
    obtain ⟨v,h⟩ := had
    exact ⟨o,LexicalDynamic.declare_existing h false,
      ⟨ext,fun y m => slots y (.tail x m)⟩,⟨v,h⟩,fun _ _ h => h⟩
  | inl miss =>
    have step : LexicalDynamic.declare o (key x) false =
        some (o.put (key x) (varProperty .undef)) := by
      rw [LexicalDynamic.declare,miss,ext];rfl
    refine ⟨_,step,⟨ext,?_⟩,⟨.undef,Object.own_put ..⟩,?_⟩
    · intro y m
      by_cases eq : key y = key x
      · exact .inr ⟨.undef,by rw [eq];exact Object.own_put ..⟩
      · cases slots y (.tail x m) with
        | inl fresh => exact .inl ((Object.own_put_other o eq _).trans fresh)
        | inr had =>
          obtain ⟨v,h⟩ := had
          exact .inr ⟨v,(Object.own_put_other o eq _).trans h⟩
    · intro k d old
      by_cases eq : k = key x
      · rw [eq,miss] at old;cases old
      · exact (Object.own_put_other o eq _).trans old

theorem entered {o : Object} {xs : List String} (ok : Suitable o xs) :
    ∃ t, Declared o xs t ∧ Ready t xs ∧ Preserves o t := by
  induction xs generalizing o with
  | nil => exact ⟨o,.done,(fun x m => nomatch m),fun _ _ h => h⟩
  | cons x xs ih =>
    obtain ⟨t,here,suit,⟨v,wrote⟩,old⟩ := one ok
    obtain ⟨u,ran,done,prior⟩ := ih suit
    refine ⟨u,.next here ran,?_,fun k d h => prior k d (old k d h)⟩
    intro y m
    cases m with
    | head => exact ⟨v,prior _ _ wrote⟩
    | tail _ mem => exact done y mem

theorem initialized (v : Objects.Value) {o : Object} {xs : List String}
    (ok : Ready o xs) :
    ∃ t, Assigned v o xs t ∧ Known t xs v ∧
      ∀ k, o.own k = some (varProperty v) → t.own k = some (varProperty v) := by
  induction xs generalizing o with
  | nil => exact ⟨o,.done,(fun x m => nomatch m),fun _ h => h⟩
  | cons x xs ih =>
    obtain ⟨w,had⟩ := ok x (.head _)
    let t := o.put (key x) (varProperty v)
    have assigned : LexicalDynamic.put o (key x) v = some t := by
      rw [LexicalDynamic.put,had];rfl
    have wrote : t.own (key x) = some (varProperty v) := Object.own_put ..
    have ready : Ready t xs := by
      intro y m
      by_cases eq : key y = key x
      · exact ⟨v,by rw [eq];exact wrote⟩
      · obtain ⟨other,good⟩ := ok y (.tail x m)
        exact ⟨other,(Object.own_put_other o eq _).trans good⟩
    obtain ⟨u,ran,done,prior⟩ := ih ready
    refine ⟨u,.next assigned ran,?_,?_⟩
    · intro y m
      cases m with
      | head => exact prior _ wrote
      | tail _ mem => exact done y mem
    · intro k old
      apply prior
      by_cases eq : k = key x
      · rw [eq];exact wrote
      · exact (Object.own_put_other o eq _).trans old

end JsProof.Test262.WordTable
