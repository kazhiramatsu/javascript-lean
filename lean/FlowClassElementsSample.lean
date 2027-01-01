import FlowClassElementsScalar
import Test262ClassElements

/-! Compute each actual array before checking the harness comparison.
    The expected list does not participate in expression evaluation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ElementFlow
open Values Objects ClassFlow Elements
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t : Store} {vs : List Datum} {c : Subject}

def prototype (cls : Installed) : ProgramStep (List Datum) :=
  (dataValue cls.ctor "prototype").bind fun
    | .object proto =>
      if proto = cls.proto then ownNames proto false else .blocked "prototype changed"
    | _ => .blocked "expected an object prototype"

theorem prototype_iff (cls : Installed) :
    Runs machine (prototype cls) h vs t ↔
      (do
        let .object proto ← readData h cls.ctor "prototype" | none
        guard (proto = cls.proto)
        return (← enumerate h proto false,h)) = some (vs,t) := by
  rw [prototype,Reads.next (data_value cls.ctor "prototype")]
  cases readData h cls.ctor "prototype" with
  | none =>
    constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · intro bad; cases bad
  | some v =>
    have single {α : Type} (v : α) (P : α → Prop) :
        (∃ w, some v = some w ∧ P w) ↔ P v :=
      ⟨fun ⟨_,eq,w⟩ => by cases eq; exact w,fun ok => ⟨v,rfl,ok⟩⟩
    rw [single]
    cases v with
    | object proto =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,guard]
      by_cases good : proto = cls.proto
      · rw [ite_eq_left good,ite_eq_left good]
        exact Reads.effect (own_names proto false)
      · rw [ite_eq_right good,ite_eq_right good]
        exact Implements.blocked _
    | _ => exact Implements.blocked _

def actual (c : Subject) : Actual → ProgramStep (List Datum)
  | .keys s => fetch (fun h => bound h (c.source s)) fun r => ownNames r true
  | .prototypeNames => fetch (fun h => lookup c.className h.extra.classes) prototype
  | .list xs => values c xs
  | .vector s name => choose (c.public s name) fun
    | .vector first more => fetch (fun h => bound h (c.source s)) fun r =>
      callVector r name first more
    | _ => .blocked "expected a private field array method"

theorem actual_iff {a : Actual} :
    Runs machine (actual c a) h vs t ↔ sample c h a = some (vs,t) := by
  cases a with
  | keys s =>
    rw [actual,fetch,Runs.read_iff,sample]
    cases bound h (c.source s) with
    | none => exact Implements.blocked _
    | some r => exact Reads.effect (own_names r true)
  | prototypeNames =>
    rw [actual,fetch,Runs.read_iff,sample]
    cases lookup c.className h.extra.classes with
    | none => exact Implements.blocked _
    | some cls => exact prototype_iff cls
  | list xs => exact values_iff
  | vector s name =>
    rw [actual,sample]
    cases c.public s name with
    | none => exact Implements.blocked _
    | some member =>
      cases member with
      | vector first rest =>
        dsimp only [choose,fetch,Option.bind_eq_bind,Option.bind_some]
        rw [Runs.read_iff]
        cases bound h (c.source s) with
        | none => exact Implements.blocked _
        | some r => exact call_vector r name first rest
      | _ => exact Implements.blocked _

def compareArray (c : Subject) (a : Comparison) : ProgramStep Unit :=
  (actual c a.actual).bind fun found => Flow.ObjectEffect.require (sameArray found a.expected)

theorem compare_array {a : Comparison} :
    Runs machine (compareArray c a) h () t ↔ sample c h a.actual = some (a.expected,t) := by
  rw [compareArray,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,run,checked⟩
    rw [Flow.ObjectEffect.require_iff,sameArray_iff] at checked
    obtain ⟨rfl,rfl⟩ := checked
    exact actual_iff.mp run
  · exact fun ok => ⟨_,_,actual_iff.mpr ok,Flow.ObjectEffect.require_iff.mpr
      ⟨(sameArray_iff _ _).mpr rfl,rfl⟩⟩

end JsProof.Test262.Classes.ElementFlow
