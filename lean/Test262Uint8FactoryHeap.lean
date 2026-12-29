import Test262Uint8Decode
import Test262Uint8Hex

/-!
The subclass constructor inherits the static method. The prototype of instances that it would create is a different object. Fresh IDs are allocated in statement order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Factory
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method key)

inductive Format where
  | base64 | hex
  deriving Repr, DecidableEq, Lean.ToExpr

def Format.method : Format → Method
  | .base64 => .fromBase64
  | .hex => .fromHex

theorem Format.static (m : Format) : m.method.factory = true := by cases m <;> rfl

structure View where
  id : Nat
  backing : Nat
  bytes : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Memory where
  images : List View := []
  constructed : Nat := 0

abbrev World := Heap Memory

/-- Projection of %Uint8Array%, %Uint8Array.prototype%, the builtin
method, and the two subsequently allocated views with distinct buffers. -/
def intrinsic (m : Format) : Object := {
  properties := [
    (key "prototype",.data (.object 1) false false false),
    (key m.method.key,.data (.object 2) true false true)]
}

def start (m : Format) : World := ⟨[intrinsic m,{},{}],{}⟩
def view : Object := {prototype := some 1}

def make (h : World) (xs : List Nat) : World :=
  let (a,h₁) := h.allocate view
  let (b,h₂) := h₁.allocate {}
  {h₂ with extra := {h.extra with images := h.extra.images ++ [⟨a,b,xs⟩]}}

def left (m : Format) (xs : List Nat) := make (start m) xs

def extend (h : World) : World :=
  let (_,h₁) := h.allocate {
    prototype := some 0, properties := [
      (key "prototype",.data (.object (h.nodes.length+1)) false false false)]}
  let (_,h₂) := h₁.allocate {
    prototype := some 1, properties := [
      (key "constructor",.data (.object h.nodes.length) true false true)]}
  h₂

def derived (m : Format) (xs : List Nat) := extend (left m xs)
def finalHeap (m : Format) (xs ys : List Nat) := make (derived m xs) ys

def trap (h : World) : Objects.Outcome Memory Objects.Value :=
  let (id,t) := h.allocate {}
  (.throwValue (.object id),{t with extra := {h.extra with constructed := h.extra.constructed+1}})

def prototype (h : World) (id : Nat) : Option Nat := (h.node id).bind Object.prototype

variable (m : Format) (xs ys : List Nat)

theorem binding (call : Calls Memory) :
    Get call (start m) 0 (key m.method.key) (.object 0) 1
      (.normal (.object 2),start m) := by cases m <;> exact get_iff.mpr rfl

theorem inherited (call : Calls Memory) :
    Get call (derived m xs) 5 (key m.method.key) (.object 5) 2
      (.normal (.object 2),derived m xs) := by cases m <;> exact get_iff.mpr rfl

theorem split (call : Calls Memory) :
    prototype (derived m xs) 5 = some 0 ∧ prototype (derived m xs) 6 = some 1 ∧
    Get call (derived m xs) 5 (key "prototype") (.object 5) 1 (.normal (.object 6),derived m xs) :=
  ⟨rfl,rfl,get_iff.mpr rfl⟩

theorem tested (call : Calls Memory) :
    Get call (left m xs) 0 (key "prototype") (.object 0) 1 (.normal (.object 1),left m xs) ∧
    Get call (finalHeap m xs ys) 0 (key "prototype") (.object 0) 1
      (.normal (.object 1),finalHeap m xs ys) ∧
    prototype (left m xs) 3 = some 1 ∧
    prototype (finalHeap m xs ys) 7 = some 1 ∧
    prototype (finalHeap m xs ys) 3 = some 1 :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl⟩

theorem distinct :
    (finalHeap m xs ys).extra.images = [⟨3,4,xs⟩,⟨7,8,ys⟩] ∧
    (finalHeap m xs ys).extra.constructed = 0 ∧
    prototype (finalHeap m xs ys) 7 ≠ some 6 := ⟨rfl,rfl,by intro no;cases no⟩

theorem if_constructed :
    (trap (derived m xs)).1 = .throwValue (.object 7) ∧
    (trap (derived m xs)).2.extra.constructed = 1 := ⟨rfl,rfl⟩

end JsProof.Test262.Uint8Factory
