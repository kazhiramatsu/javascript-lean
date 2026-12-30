import Test262RegExpInstanceStorageOperations

/-! Reads of the mutable binding and of the saved valueOf holder are
separate. A successful operation carries the complete successor frame. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

inductive Command where
  | newLiteral (src : Source)
  | assign (n : Nat)
  | capture (n : Nat)
  | define (change : Change)
  | exec (subject : Text) (caught : Bool)
  | inspect (value : Operand)
  | read (n : Nat)
  | writable (b : Bool)
  deriving Repr, Lean.ToExpr

def assign (f : Frame) (n : Nat) : Option Frame := do
  let a ← f.current
  let t ← store f.heap a.id (natValue n)
  return {f with heap := t}

def read (f : Frame) (n : Nat) : Option Frame := do
  let a ← f.current
  let (.normal v,t) ← StringScripts.lookup f.heap a.id lastKey | none
  if v = natValue n then some {f with heap := t} else none

def action (f : Frame) : Command → Option Frame
  | .newLiteral src => create f src
  | .assign n => assign f n
  | .capture n => capture f n
  | .define change => define f change
  | .exec s c => exec f s c
  | .inspect arg => probe f arg
  | .read n => read f n
  | .writable b => flag f b

inductive Action (f : Frame) : Command → Frame → Prop
  | newLiteral : Created f src g → Action f (.newLiteral src) g
  | assign : f.current = some a →
      Set getter f.heap a.id lastKey (natValue n) (.object a.id) 3 (.normal true,t) →
      Action f (.assign n) {f with heap := t}
  | capture : Captured f n g → Action f (.capture n) g
  | define : Defined f change g → Action f (.define change) g
  | exec : Executed f subject caught g → Action f (.exec subject caught) g
  | inspect : Probed f arg → Action f (.inspect arg) f
  | read : f.current = some a →
      Get getter f.heap a.id lastKey (.object a.id) 3 (.normal (natValue n),t) →
      Action f (.read n) {f with heap := t}
  | writable : Saw f b → Action f (.writable b) f

theorem performed (ok : action f cmd = some g) : Action f cmd g := by
  cases cmd with
  | newLiteral => exact .newLiteral (created ok)
  | assign =>
    obtain ⟨_,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .assign ref (stored yes)
  | capture => exact .capture (captured ok)
  | define => exact .define (defined ok)
  | exec => exact .exec (executed ok)
  | inspect => obtain ⟨yes,rfl⟩ := probed ok; exact .inspect yes
  | read n =>
    obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,t⟩,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal v =>
      change (if v = natValue n then some _ else none) = _ at done
      split at done
      next eq => subst v; cases done; exact .read ref (StringScripts.lookup_iff.mp yes)
      next => cases done
    | _ => cases done
  | writable => obtain ⟨yes,rfl⟩ := observed ok; exact .writable yes

def run (f : Frame) : List Command → Option Frame
  | [] => some f
  | c::cs => do run (← action f c) cs

inductive Runs : Frame → List Command → Frame → Prop
  | done : Runs f [] f
  | more : Action f c g → Runs g cs t → Runs f (c::cs) t

theorem ran (ok : run f cs = some t) : Runs f cs t := by
  induction cs generalizing f with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    obtain ⟨_,yes,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (performed yes) (ih more)

end JsProof.Test262.RegExpInstanceStorage
