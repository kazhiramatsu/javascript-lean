import JSourceInheritedNames
import JSourceReadAgree

/-! The Test262 BoxedBrand heap and JSCert use different addresses.
      Their method identifiers are paired by a reversible renaming.
      Four absent names in the smaller realm are kept explicit. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup)
open JsProof.Test262.BoxedBrand (Family freshId)
variable {setup : Setup} {k : Objects.Key}

def Inherited.swapId (n : Nat) : Nat :=
  if n = 12 then 71 else if n = 71 then 12 else
  if n = 13 then 72 else if n = 72 then 13 else n

def Inherited.rename : Objects.Value → Objects.Value
  | .object i => .object (Inherited.swapId i)
  | v => v

theorem Inherited.involution (v : Objects.Value) :
    Inherited.rename (Inherited.rename v) = v := by
  cases v with
  | object i =>
    by_cases a : i = 12
    · subst i; rfl
    by_cases b : i = 71
    · subst i; rfl
    by_cases c : i = 13
    · subst i; rfl
    by_cases d : i = 72
    · subst i; rfl
    simp only [Inherited.rename,Inherited.swapId,a,b,c,d,ite_false]
  | _ => rfl

def Inherited.stringHome := BoxedBrand.familyNode .string
def Inherited.objectHome := BoxedBrand.parent none 6

def Inherited.older (k : Objects.Key) :=
  ((Inherited.table 70).own k).orElse fun _ => (Inherited.table 61).own k

def Inherited.smaller (k : Objects.Key) :=
  (Inherited.stringHome.own k).orElse fun _ => Inherited.objectHome.own k

def Inherited.omitted : List Objects.Key :=
  ["constructor","hasOwnProperty","isPrototypeOf","propertyIsEnumerable"].map
    (fun s => .string (Inherited.name s))

def Inherited.keys : List Objects.Key :=
  (Inherited.table 70).creationOrder ++ (Inherited.table 61).creationOrder ++
    Inherited.stringHome.creationOrder ++ Inherited.objectHome.creationOrder ++
    Inherited.omitted

def Inherited.matchesAt (k : Objects.Key) : Bool :=
  decide (((StringGet.pick (Inherited.smaller k)).map Inherited.rename =
    StringGet.pick (Inherited.older k)) ↔ k ∉ Inherited.omitted)

theorem Inherited.checked :
    Inherited.keys.all Inherited.matchesAt = true := by
  decide +kernel

theorem Inherited.unlisted {k : Objects.Key} {o : Object}
    (absent : k ∉ o.creationOrder) : o.own k = none := by
  cases h : o.own k with
  | none => rfl
  | some => exact False.elim (absent ((o.mem_creationOrder k).mpr (by rw [h];rfl)))

theorem Inherited.home_iff (k : Objects.Key) :
    ((StringGet.pick (Inherited.smaller k)).map Inherited.rename =
      StringGet.pick (Inherited.older k)) ↔ k ∉ Inherited.omitted := by
  by_cases inList : k ∈ Inherited.keys
  · exact of_decide_eq_true (List.all_eq_true.mp Inherited.checked _ inList)
  simp only [Inherited.keys,List.mem_append,not_or] at inList
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := inList
  rw [Inherited.smaller,Inherited.older,Inherited.unlisted a,Inherited.unlisted b,
    Inherited.unlisted c,Inherited.unlisted d]
  exact iff_of_true rfl e

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.involution
#print axioms JsProof.JSCert.Source.Inherited.checked
#print axioms JsProof.JSCert.Source.Inherited.unlisted
#print axioms JsProof.JSCert.Source.Inherited.home_iff
