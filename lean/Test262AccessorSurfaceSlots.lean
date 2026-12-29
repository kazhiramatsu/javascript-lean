import Test262SymbolDescriptorRead
import Test262GlobalNames
import Test262PropertySites
import Test262IntrinsicOwnMaterialize

/-! Intrinsic accessor and symbol method signatures for ordinary
property observations. The key identity, holder, getter name and
length come from the standard, independently of the Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AccessorSurface
open Objects
open Values (Text)
open Assignments (ascii)

inductive Slot where
  | byteLength | maxByteLength | resizable | detached
  | sharedLength | sharedMax | growable
  | source | bufferSpecies | regexpSpecies
  | toPrimitive | hasInstance
  deriving Repr, Lean.ToExpr, DecidableEq

def Slot.root : Slot → String
  | .sharedLength | .sharedMax | .growable => "SharedArrayBuffer"
  | .source | .regexpSpecies => "RegExp"
  | .toPrimitive => "Date"
  | .hasInstance => "Function"
  | _ => "ArrayBuffer"

def Slot.species : Slot → Bool
  | .bufferSpecies | .regexpSpecies => true
  | _ => false

def Slot.getter : Slot → Bool
  | .toPrimitive | .hasInstance => false
  | _ => true

def Slot.title : Slot → String
  | .byteLength | .sharedLength => "byteLength"
  | .maxByteLength | .sharedMax => "maxByteLength"
  | .resizable => "resizable"
  | .growable => "growable"
  | .detached => "detached"
  | .source => "source"
  | .bufferSpecies | .regexpSpecies => "[Symbol.species]"
  | .toPrimitive => "[Symbol.toPrimitive]"
  | .hasInstance => "[Symbol.hasInstance]"

def Slot.key (s : Slot) : Key :=
  match s with
  | .bufferSpecies | .regexpSpecies => .symbol Symbols.Constant.species.id
  | .toPrimitive => .symbol Symbols.Constant.toPrimitive.id
  | .hasInstance => .symbol Symbols.Constant.hasInstance.id
  | _ => .string (ascii s.title)

def Slot.path (s : Slot) := if s.species then [s.root] else [s.root,"prototype"]
def Slot.label (s : Slot) := if s.getter then "get " ++ s.title else s.title
def Slot.arity (s : Slot) := if s.getter then 0 else 1
def Slot.method (s : Slot) : Properties.Method := ⟨s.path,s.title,s.label,s.arity⟩

def allSlots : List Slot :=
  [.byteLength,.maxByteLength,.resizable,.detached,.sharedLength,.sharedMax,.growable,
    .source,.bufferSpecies,.regexpSpecies,.toPrimitive,.hasInstance]

def lookup (owner : List String) (key : Key) : Option Slot :=
  match allSlots.filter (fun s => decide (s.path = owner ∧ s.key = key)) with
  | [s] => some s
  | _ => none

theorem resolved (s : Slot) : lookup s.path s.key = some s := by cases s <;> rfl

theorem located {owner : List String} {key : Key} {s : Slot}
    (hit : lookup owner key = some s) : s.path = owner ∧ s.key = key := by
  unfold lookup at hit
  cases eq : allSlots.filter (fun x => decide (x.path = owner ∧ x.key = key)) with
  | nil => rw [eq] at hit;cases hit
  | cons u us =>
    rw [eq] at hit
    cases us with
    | nil =>
      cases hit
      have mem : s ∈ allSlots.filter (fun x => decide (x.path = owner ∧ x.key = key)) :=
        by rw [eq];exact .head _
      exact of_decide_eq_true (List.mem_filter.mp mem).2
    | cons => cases hit

def getterDesc := Descriptor.accessor (some 2) none false true

def Slot.desc (s : Slot) :=
  if s.getter then getterDesc else
    Descriptor.data (.object 2) false false (decide (s = .toPrimitive))

def Slot.holder (s : Slot) := ({} : Object).put s.key s.desc

def Slot.site (s : Slot) (field : Properties.Field) : Properties.Site := ⟨s.method,field⟩

def Slot.function (s : Slot) : Object :=
  { properties := [(.string (ascii "length"),(s.site .length).descriptor 2),
                   (.string (ascii "name"),(s.site .name).descriptor 2)] }

def initial (s : Slot) : Heap Unit := {nodes := [{},s.holder,s.function],extra := ()}

theorem installed (s : Slot) :
    (initial s).node 1 = some s.holder ∧ s.holder.own s.key = some s.desc :=
  ⟨rfl,Object.own_put ..⟩

theorem locked : Slot.hasInstance.desc = .data (.object 2) false false false := rfl

theorem ordinary_symbol :
    Slot.toPrimitive.desc = .data (.object 2) false false true := rfl

theorem accessor {s : Slot} (g : s.getter = true) : s.desc = getterDesc := by
  rw [Slot.desc,ite_eq_left g]

theorem method {s : Slot} (m : s.getter = false) (call : Calls Unit) :
    Get call (initial s) 1 s.key (.object 1) 1 (.normal (.object 2),initial s) := by
  have own := (installed s).2
  rw [Slot.desc,m] at own
  exact ⟨_,.own (installed s).1 own,.data⟩

end JsProof.Test262.AccessorSurface
