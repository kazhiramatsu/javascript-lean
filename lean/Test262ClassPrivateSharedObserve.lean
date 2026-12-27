import Test262ClassPrivateSharedCheck
import Test262ClassPrivateSharedInvoke

/-!
Each call returns to a fresh read of the function's name. Field
observations use this.#b internally and the bGetter accessor externally.
Both paths read the result of the private call made during initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def named (inside : Bool) (site : Site) (h : World) (i : ObjectId)
    (run : Option World) (title : Datum) : Option World := do
  guard (decide (select inside site h i = some (.object site.fn)))
  let t ← run
  guard (decide (select inside site t i = some (.object site.fn)))
  guard (decide (observe t site.fn (key "name") .read = some (.primitive title)))
  return t

def Named (inside : Bool) (site : Site) (h : World) (i : ObjectId)
    (run : World → Prop) (title : Datum) (t : World) :=
  Selected inside site h i ∧ run t ∧ Selected inside site t i ∧
    Observed t site.fn (key "name") .read (.primitive title)

def second (inside : Bool) (site : Site) (h : World) (i : ObjectId) :=
  if inside then direct h (site.addr i "b") else via h i (key "bGetter")

def Second (inside : Bool) (site : Site) (h : World) (i : ObjectId) (d : Datum) :=
  if inside then Direct h (site.addr i "b") (.primitive d)
  else Via h i (key "bGetter") (.primitive d)

def measure (inside : Bool) (site : Site) (h : World) (i : ObjectId) (d : Datum) :
    Observation → Option World
  | .ordinary v title => named inside site h i (ordinary site h i d v) title
  | .generator v done title => named inside site h i (iterate site h i d v done) title
  | .fields a b => do
    guard (decide (observe h i (key "a") .read = some (.primitive a)))
    guard (decide (second inside site h i = some (.primitive b)))
    return h

def Measured (inside : Bool) (site : Site) (h : World) (i : ObjectId) (d : Datum) :
    Observation → World → Prop
  | .ordinary v title,t => Named inside site h i (Ordinary site h d v) title t
  | .generator v done title,t => Named inside site h i (Iterated site h i d v done) title t
  | .fields a b,t =>
    Observed h i (key "a") .read (.primitive a) ∧ Second inside site h i b ∧ h = t

variable {inside : Bool} {site : Site} {i : ObjectId} {h t : World}
  {d title : Datum} {obs : Observation}

theorem named_iff {run : Option World} {rel : World → Prop} (link : run = some t ↔ rel t) :
    named inside site h i run title = some t ↔ Named inside site h i rel title t := by
  constructor
  · intro ok
    obtain ⟨_,called,ok⟩ := unpack ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,again,ok⟩ := unpack ok
    obtain ⟨_,name,last⟩ := unpack ok
    cases last
    exact ⟨select_iff.mp (of_decide_eq_true (guarded called)),link.mp ran,
      select_iff.mp (of_decide_eq_true (guarded again)),observe_iff.mp (of_decide_eq_true (guarded name))⟩
  · rintro ⟨called,ran,again,name⟩
    unfold named
    exact repack (by rw [decide_eq_true (select_iff.mpr called)];rfl)
      (repack (link.mpr ran) (by rw [decide_eq_true (select_iff.mpr again),
        decide_eq_true (observe_iff.mpr name)];rfl))

theorem second_iff :
    second inside site h i = some (.primitive d) ↔ Second inside site h i d := by
  cases inside
  · exact via_iff
  · exact direct_iff

theorem measure_iff :
    measure inside site h i d obs = some t ↔ Measured inside site h i d obs t := by
  cases obs with
  | ordinary => exact named_iff ordinary_iff
  | generator => exact named_iff iterate_iff
  | fields =>
    rw [measure,Measured]
    constructor
    · intro ok
      obtain ⟨_,own,ok⟩ := unpack ok
      obtain ⟨_,hidden,done⟩ := unpack ok
      cases done
      exact ⟨observe_iff.mp (of_decide_eq_true (guarded own)),
        second_iff.mp (of_decide_eq_true (guarded hidden)),rfl⟩
    · rintro ⟨own,hidden,rfl⟩
      rw [decide_eq_true (observe_iff.mpr own),decide_eq_true (second_iff.mpr hidden)];rfl
end JsProof.Test262.ClassPrivateShared
