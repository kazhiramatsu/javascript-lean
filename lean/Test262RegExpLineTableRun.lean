import Test262RegExpLineTableBody

/-! Initialization and the complete counted loop. Reaching the end
requires the actual Boolean comparison against the final array length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpLineTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number declare Declared declared)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName)
open JsProof.Test262.RegExpLine (initial evalName)
open Objects.RegExpTrailing (diagnose Failure Bad evaluate Raised)

def atoms (xs : List Text) : List Atom := xs.map fun s => .primitive (.text s)
def names (p : Program) := [p.table,p.counter,p.current]

def setup (p : Program) : Option (ObjectId × World) := do
  let h ← declare initial (names p)
  let (i,t) := h.allocate empty
  let (_,u) ← fill i (atoms p.inputs) 0 t
  let z ← place u p.table (.object i)
  return (i,← place z p.counter (number 0))

def Setup (p : Program) (i : ObjectId) (out : World) :=
  ∃ h t u z vs, (∀ strict, Declared strict initial (names p) h) ∧ h.node i = none ∧
    h.allocate empty = (i,t) ∧ Filled i (atoms p.inputs) 0 t vs u ∧
    Placed u p.table (.object i) z ∧ Placed z p.counter (number 0) out

theorem prepared (ok : setup p = some (i,out)) : Setup p i out := by
  obtain ⟨h,bindings,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,u⟩,made,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,table,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨t,count,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  exact ⟨h,_,u,z,_,declared bindings,h.allocate_fresh empty,rfl,filled made,placed table,placed count⟩

def rows (p : Program) (a : Nat) : Nat → List Text → World → Option World
  | i,[],h =>
    if resolve h (condition p a i) ∧ (Number.ofNat i).lt (.ofNat p.inputs.length) = false
    then some h else none
  | i,s::ss,h => do rows p a (i+1) ss (← visit p a i s h)

inductive Ran (p : Program) (a : Nat) : Nat → List Text → World → World → Prop where
  | done : Resolved h (condition p a i) → (Number.ofNat i).lt (.ofNat p.inputs.length) = false →
      Ran p a i [] h h
  | next : Visited p a i s h u → Ran p a (i+1) ss u t → Ran p a i (s::ss) h t

theorem ran (ok : rows p a i ss h = some t) : Ran p a i ss h t := by
  induction ss generalizing i h with
  | nil =>
    rw [rows] at ok
    split at ok
    next yes => cases ok;exact .done (resolved yes.1) yes.2
    next => cases ok
  | cons s ss ih =>
    obtain ⟨_,step,next⟩ := Assign.bind_some_iff.mp ok
    exact .next (visited step) (ih next)

theorem Ran.each (ok : Ran p a i ss h t) (mem : s ∈ ss) : ∃ u v, Expected p s u v := by
  induction ok with
  | done => cases mem
  | next first _ ih =>
    cases mem with
    | head =>
      obtain ⟨_,_,_,out,_⟩ := first.body
      exact ⟨_,_,out⟩
    | tail _ tail => exact ih tail

def run (p : Program) : Option World := do
  let (a,h) ← setup p
  rows p a 0 p.inputs h

def check (p : Program) := (run p).isSome

def Verified (p : Program) := ∃ a h t, Setup p a h ∧ Ran p a 0 p.inputs h t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨a,h⟩,init,rest⟩ := Assign.bind_some_iff.mp hit
    exact ⟨a,h,t,prepared init,ran rest⟩

theorem Verified.permitted (ok : Verified p) (grant : ∀ s ∈ p.inputs, allow s = true)
    (member : s ∈ p.inputs) : ∃ h t, Expected p s h t ∧
      Raised allow s syntaxPrototype (thunk h) (thunk h).nodes.length t := by
  obtain ⟨_,_,_,_,done⟩ := ok
  obtain ⟨u,v,valid⟩ := done.each member
  exact ⟨u,v,valid,valid.fresh allow (grant s member)⟩

end JsProof.Test262.RegExpLineTable
