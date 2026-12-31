import Test262AnnexDateExecution
import ObjectExoticPrimitive
import ObjectStringConversion
import Test262Assert

/-! Register writes by falling-through valueOf functions. A number
literal is an exact natural in the admitted range. Record every write,
including successive writes to the same binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

structure Assignment where
  other : Bool
  n : Nat
  deriving Lean.ToExpr

inductive Input where
  | nan
  | object (body : Assignment)
  deriving Lean.ToExpr

structure Registers where
  first : Nat
  second : Nat
  trace : List Assignment
  deriving Lean.ToExpr

def record (r : Registers) (a : Assignment) : Registers :=
  if a.other then {r with second:=a.n,trace:=a::r.trace}
  else {r with first:=a.n,trace:=a::r.trace}

def effects (r : Registers) : List Input → Registers
  | [] => r
  | .nan :: xs => effects r xs
  | .object a :: xs => effects (record r a) xs

def events : List Input → List Assignment
  | [] => []
  | .nan :: xs => events xs
  | .object a :: xs => a :: events xs

theorem trace (r : Registers) (xs : List Input) :
    (effects r xs).trace = (events xs).reverse ++ r.trace := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | nan => exact ih r
    | object a =>
      rw [effects,ih,events,List.reverse_cons,List.append_assoc]
      cases a with
      | mk other n => cases other <;> rfl

abbrev W := World Registers

structure Active (w : W) : Prop where
  ready : Ready w
  parent : w.heap.node table.realm.objectProto = some {}

theorem active (r : Registers) : Active (AnnexDate.initial r) := ⟨AnnexDate.ready _,rfl⟩

variable {w u : W}

theorem Active.kept (h : Active w) (ext : w.extendsHeap u) : Active u :=
  ⟨h.ready.preserved ext,(ext.2 _ _ h.parent).1⟩

def replace (w : W) (r : Registers) : W := {w with heap:={w.heap with extra:=r}}

theorem Active.replace (h : Active w) (r : Registers) : Active (replace w r) :=
  ⟨h.ready.objects rfl h.ready.base.base.bare,h.parent⟩

theorem Active.put (h : Active w) {i e} (obj : Holds table.realm w i e)
    (e' : Epoch) : Active (w.put i e') :=
  ⟨h.ready.put (DateTable.Holds.distinct h.ready.base obj) _,h.parent⟩

def invalids : List Input → List Epoch
  | [] => []
  | _ :: xs => .invalid :: invalids xs

theorem count (xs : List Input) : (invalids xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [invalids,List.length_cons,ih];rfl

def nan : V := .primitive (.number .nan)

end JsProof.Test262.DateSetterEffects
