import Test262ClassPrivateOrderGetter

/-!
For-in and for-of obtain their first value before evaluating the
assignment target. Object and array patterns evaluate the non-pattern
target first. A failed write closes each live iterating cursor. The
unmodified array iterator inherits no return method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)
open Objects.Assignment
open Objects.Compound (chain Flow)

structure Cursor where
  source : ObjectId
  iterator : Option ObjectId
  heap : World

def one (n : Nat) : Object := {properties := [(key "a",.fresh (num n))]}
def array (xs : List V) := Arrays.build none xs.length (xs.map some)

def arrayCursor (xs : List V) (h : World) : Cursor :=
  let (src,t) := h.allocate (array xs)
  let (it,u) := t.allocate {}
  ⟨src,some it,u⟩

def plainCursor (obj : Object) (h : World) : Cursor :=
  let (id,t) := h.allocate obj
  ⟨id,none,t⟩

def Pattern.prepare (n : Nat) (h : World) : Pattern → Cursor
  | .element | .iterate => arrayCursor [num n] h
  | .enumerate | .property => plainCursor (one n) h

def inert : Objects.Calls Memory := fun _ _ _ h => (.throwValue .undef,h)
def closing : Objects.Assignment.Closing.Hooks Memory := ⟨inert,fun _ _ => false⟩

def arrayHead (id : ObjectId) : Extract := fun h => do
  let (.normal size,t) ← get inert h id Assign.lengthKey (.object id) h.nodes.length | none
  guard (decide (size = num 1))
  get inert t id (Assign.indexKey 0) (.object id) t.nodes.length

def Pattern.fetch (src : ObjectId) : Pattern → Extract
  | .iterate | .element => arrayHead src
  | .enumerate => fun h => do
    let o ← h.node src
    let [name] := o.ownKeys.filterMap (Enumerate.visible o) | none
    return (.normal name,h)
  | .property => fun h => get inert h src (key "a") (.object src) h.nodes.length

def Pattern.loop : Pattern → Bool
  | .iterate | .enumerate => true
  | .element | .property => false

def fixed (v : V) : Extract := fun h => some (.normal v,h)

def perform (loop : Bool) (a : Address) (read : Extract) (h : World) :=
  if loop then
    chain (read h) fun v t => assign (some a) (fixed v) t
  else assign (some a) read h

def Performed (loop : Bool) (a : Address) (read : Extract) (h : World) (out : Outcome Memory V) :=
  if loop then
    Flow (read h) (fun v t => Assigned (some a) (fixed v) t) out
  else Assigned (some a) read h out

def finalize (it : Option ObjectId) (h : World) : Option (Outcome Memory V) :=
  match it with
  | none => some (.typeError,h)
  | some id => Closing.close closing h id .typeError

def Closed (it : Option ObjectId) (h : World) (out : Outcome Memory V) :=
  match it with
  | none => out = (Objects.Completion.typeError,h)
  | some id => Closing.Closed closing h id .typeError out

/-- Only the wrong-brand failure is accepted in this path. -/
def single (mode : Pattern) (n : Nat) (a : Address) (h : World) : Option (Outcome Memory V) := do
  let c := mode.prepare n h
  let (.typeError,t) ← perform mode.loop a (mode.fetch c.source) c.heap | none
  finalize c.iterator t

def Failed (mode : Pattern) (n : Nat) (a : Address) (h : World) (out : Outcome Memory V) :=
  let c := mode.prepare n h
  ∃ t, Performed mode.loop a (mode.fetch c.source) c.heap (.typeError,t) ∧ Closed c.iterator t out

variable {p : Pattern} {n : Nat} {a : Address} {h t : World} {out : Outcome Memory V}
  {loop : Bool} {read : Extract} {it : Option ObjectId}

theorem perform_iff : perform loop a read h = some out ↔ Performed loop a read h out := by
  cases loop with
  | false => exact assign_iff (address := some a) (extract := read) (h := h) (out := out)
  | true => exact Objects.Compound.chain_iff fun _ _ _ => assign_iff

theorem close_iff : finalize it h = some out ↔ Closed it h out := by
  cases it with
  | none =>
    constructor
    · intro ok;cases ok;rfl
    · intro ok;cases ok;rfl
  | some => exact Closing.close_iff

theorem single_iff : single p n a h = some out ↔ Failed p n a h out := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,ran,done⟩ := unpack ok
    cases tag <;> try cases done
    exact ⟨_,perform_iff.mp ran,close_iff.mp done⟩
  · rintro ⟨_,ran,closed⟩
    exact repack (perform_iff.mpr ran) (close_iff.mpr closed)

theorem perform_absent {v : V} (next : read h = some (.normal v,t))
    (absent : Classes.findSlot t a = none) :
    perform loop a read h = some (.typeError,t) := by
  cases loop with
  | false => exact missing_after next absent
  | true =>
    rw [perform,ite_eq_left rfl,next]
    exact missing_after (extract := fixed v) rfl absent
end JsProof.Test262.ClassPrivateOrder
