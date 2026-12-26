import ObjectModel

/- ECMA-262 (2025) 10.1.8.1 and 10.1.9.2 for ordinary objects only.
   Prototype inspection has no effects. Each getter or setter call is a
   single external action retaining the original receiver and final state. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects

structure Found where
  owner : ObjectId
  descriptor : Descriptor
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type}

-- Outer none denotes a dangling identity or an insufficient budget.
-- Inner none denotes a successful search reaching a null prototype.
def search (h : Heap S) (base : ObjectId) (key : Key) (fuel : Nat) : Option (Option Found) :=
  match fuel with
  | 0 => none
  | remaining + 1 =>
    match h.node base with
    | none => none
    | some o =>
      match o.own key with
      | some d => some (some ⟨base,d⟩)
      | none =>
        match o.prototype with
        | none => some none
        | some parent => search h parent key remaining

def readDescriptor (call : Calls S) (h : Heap S) (receiver : Value) :
    Option Descriptor → Outcome S Value
  | none => (.normal .undef,h)
  | some (.data value ..) => (.normal value,h)
  | some (.accessor none ..) => (.normal .undef,h)
  | some (.accessor (some getter) ..) => call getter receiver [] h

def get (call : Calls S) (h : Heap S) (base : ObjectId) (key : Key) (receiver : Value)
    (fuel : Nat) : Option (Outcome S Value) :=
  (search h base key fuel).map fun hit => readDescriptor call h receiver (hit.map Found.descriptor)

-- These are exactly the value-only update and creation cases. Existing
-- data attributes survive, even when the object is nonextensible.
def Object.replacement (o : Object) (key : Key) (value : Value) : Option Descriptor :=
  match o.own key with
  | none => if o.extensible then some (.fresh value) else none
  | some (.data _ true e c) => some (.data value true e c)
  | _ => none

def writeData (h : Heap S) (key : Key) (value receiver : Value) : Option (Outcome S Bool) :=
  match receiver with
  | .object id =>
    match h.node id with
    | none => none
    | some o =>
      match o.replacement key value with
      | none => some (.normal false,h)
      | some d => some (.normal true,h.setNode id (o.put key d))
  | _ => some (.normal false,h)

-- A chain miss has the same effect as finding a writable data property.
-- A setter's normal return value is discarded, including false.
def writeDescriptor (call : Calls S) (h : Heap S) (key : Key) (value receiver : Value) :
    Option Descriptor → Option (Outcome S Bool)
  | none | some (.data _ true ..) => writeData h key value receiver
  | some (.data _ false ..) | some (.accessor _ none ..) => some (.normal false,h)
  | some (.accessor _ (some setter) ..) => some (Outcome.map (fun _ => true)
      (call setter receiver [value] h))

def set (call : Calls S) (h : Heap S) (base : ObjectId) (key : Key) (value receiver : Value)
    (fuel : Nat) : Option (Outcome S Bool) :=
  (search h base key fuel).bind fun hit =>
    writeDescriptor call h key value receiver (hit.map Found.descriptor)

-- The caller has already inspected the current object. The budget here
-- counts any additional prototype inspections.
def setWithOwnDescriptor (call : Calls S) (h : Heap S) (o : Object) (key : Key)
    (value receiver : Value) (own : Option Descriptor) (remaining : Nat) :
    Option (Outcome S Bool) :=
  match own, o.prototype with
  | none, some parent => set call h parent key value receiver remaining
  | _, _ => writeDescriptor call h key value receiver own

def strictResult (value : Value) : Outcome S Bool → Outcome S Value
  | (.normal true,h) => (.normal value,h)
  | (.normal false,h) => (.typeError,h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue v,h) => (.throwValue v,h)

-- Strict assignment evaluates to the right-hand value on success.
def strictSet (call : Calls S) (h : Heap S) (base : ObjectId) (key : Key)
    (value receiver : Value) (fuel : Nat) : Option (Outcome S Value) :=
  (set call h base key value receiver fuel).map (strictResult value)

end JsProof.Objects
