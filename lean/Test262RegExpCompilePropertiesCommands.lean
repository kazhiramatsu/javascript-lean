import Test262RegExpCompilePropertiesClone

/-! Resolution of the observer uses the actual global binding
in the current heap. No expected count is passed to a descriptor,
an internal-slot copy or a callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open RegExpRecompile (Machine number)
open RegExpIterator (globalId)

inductive Command where
  | define (name : String)
  | copy (left right : String)
  | check (counter : String) (expected : Nat)
  deriving Lean.ToExpr

def observation (k : String) (n : Nat) : RegExpMatch.Lookup :=
  ⟨globalId,PrimitiveHome.key k,.primitive (number n)⟩

def step (name : String) (b : Bag) (m : Machine) : Command → Option Machine
  | .define target => install name b m target
  | .copy left right => clone m left right
  | .check k n => if test m.heap (observation k n) then some m else none

inductive Step (name : String) (b : Bag) (m : Machine) : Command → Machine → Prop where
  | define : Installed name b m k t → Step name b m (.define k) t
  | copy : Cloned m left right t → Step name b m (.copy left right) t
  | check : Read m.heap (observation k n) → Step name b m (.check k n) m

theorem stepped (ok : step name b m c = some t) : Step name b m c t := by
  cases c with
  | define => exact .define (installed ok)
  | copy => exact .copy (cloned ok)
  | check =>
    rw [step] at ok
    split at ok
    next hit => cases ok;exact .check (read hit)
    next => cases ok

def execute (name : String) (b : Bag) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,c :: cs => do execute name b (← step name b m c) cs

inductive Ran (name : String) (b : Bag) : Machine → List Command → Machine → Prop where
  | done : Ran name b m [] m
  | next : Step name b m c t → Ran name b t cs u → Ran name b m (c :: cs) u

theorem executed (ok : execute name b m cs = some t) : Ran name b m cs t := by
  induction cs generalizing m with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨_,one,more⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (stepped one) (ih more)

end JsProof.Test262.RegExpCompileProperties
