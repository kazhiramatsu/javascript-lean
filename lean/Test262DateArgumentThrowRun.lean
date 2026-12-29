import Test262DateArgumentGetter

/-!
Either GetMethod itself abruptly completes or its successfully
retrieved method throws. The call count, function, receiver, arguments
and fresh exception are part of the execution witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateArgumentThrow
open Objects Objects.Dates DateJSONCall
open DateArgument (Store target Execute)
open DateHintRealm (symbol)
open GeneratorMeta (V key)

inductive Site where
  | getter
  | method
  deriving Lean.ToExpr

structure Program where
  site : Site
  wantsTest : Bool
  deriving Lean.ToExpr

def method : Store :=
  let w := DateArgument.initial
  {w with heap := register w.heap 23 (.raise [])}

def initial : Site → Store
  | .getter => DateArgumentGetter.poisoned
  | .method => method

def Setup : Site → Prop
  | .getter => DateArgumentGetter.Defined
  | .method => DateArgument.Installed

def event : Site → Event
  | .getter => ⟨24,target,[]⟩
  | .method => ⟨23,target,[Conversion.Exotic.argument none]⟩

def fresh (k : Site) := (initial k).heap.nodes.length
def trace (k : Site) :=
  let e := event k
  push (initial k).heap e.fn e.receiver e.args
def after (k : Site) := ((trace k).allocate (message [])).2

def Took : Site → Prop
  | .getter => Get getter (initial .getter).heap 22 (.symbol symbol) target 4
      (.throwValue (.object (fresh .getter)),after .getter)
  | .method =>
      Get getter method.heap 22 (.symbol symbol) target 4 (.normal (.object 23),method.heap) ∧
      ops.conv.call method.heap (.object 23) target [Conversion.Exotic.argument none] =
        some (.throwValue (.object (fresh .method)),after .method)

structure Threw (k : Site) : Prop where
  setup : Setup k
  load : Took k
  ran : Execute (initial k) (.throwValue (.object (fresh k)),after k)
  before : (initial k).heap.node (fresh k) = none
  raised : (after k).node (fresh k) = some (message [])
  once : (after k).extra.events = [event k]
  kept : ∀ j o, (initial k).heap.node j = some o → (after k).node j = some o

theorem threw (k : Site) : Threw k := by
  refine ⟨?_,?_,?_,(initial k).heap.allocate_fresh (message []),(trace k).node_allocate (message []),?_,?_⟩
  · cases k with
    | getter => exact DateArgumentGetter.defined
    | method => exact DateArgument.installed
  · cases k with
    | getter => exact get_iff.mpr rfl
    | method => exact ⟨get_iff.mpr rfl,rfl⟩
  · cases k <;> exact Argument.run_iff.mp rfl
  · cases k <;> rfl
  · exact fun _ _ hit => Heap.allocate_preserves (h := trace k) hit _

def check (p : Program) := (observe p.wantsTest (.throwValue (.object (fresh p.site)))
  (after p.site)).isSome

def Verified (p : Program) :=
  Threw p.site ∧ ∃ h, Caught p.wantsTest (.throwValue (.object (fresh p.site))) (after p.site) h

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  generalize seen : observe _ _ _ = answer at ok
  cases answer with
  | none => cases ok
  | some h => exact ⟨threw p.site,h,caught seen⟩

end JsProof.Test262.DateArgumentThrow
