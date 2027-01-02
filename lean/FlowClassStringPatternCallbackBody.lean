import FlowClassStringPatternAddition
import Test262StringPatternCallback

/-! The replacer has no formal aliases. Its two bracket reads are
    projections of the actual argument object, including in sloppy
    mode. A numeric offset cannot be silently coerced by this body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringPatternReplace (text)
open StringPatternTemplate.TemplateFlow (plus plus_iff)
open Values (Text)

def inputs (b : Body) (args : List V) : Code (Text × Text) :=
  fetch (slot args b.left) fun
  | .primitive (.text x) => fetch (slot args b.right) fun
    | .primitive (.text y) => .done (x,y)
    | _ => .blocked "right capture"
  | _ => .blocked "left capture"

theorem inputs_effect (b args h) : Reads h (inputs b args) (operands b args) := by
  rw [inputs,operands,Reads]
  cases slot args b.left with
  | none => rfl
  | some v =>
    rcases v with (_|_|_|_|_|_)|_|_ <;> try rfl
    cases slot args b.right with
    | none => rfl
    | some u => rcases u with (_|_|_|_|_|_)|_|_ <;> rfl

theorem projections {b args h x y t}
    (run : Runs machine (inputs b args) h (x,y) t) (strict : Bool) (f it : ObjectId) :
    t = h ∧
    (Full args strict f it).own (Assign.indexKey b.left) = some (.fresh (text x)) ∧
    (Full args strict f it).own (Assign.indexKey b.right) = some (.fresh (text y)) := by
  rw [Flow.Linear.runs_iff,inputs_effect] at run
  cases found : operands b args with
  | none => rw [found] at run; cases run
  | some a =>
    rw [found] at run
    cases run
    exact ⟨rfl,full_slot (picked found).1 ..,full_slot (picked found).2 ..⟩

def call (b : Body) (self : V) (args : List V) : OutcomeCode V :=
  insist (decide (self = .undef)) <|
    (inputs b args).bind fun xy =>
      (plus xy.1 (text xy.2)).bind fun s => .done (.normal (text s))

theorem call_effect (b self args h) :
    effect (call b self args) h = applyBody b h self args := by
  rw [call,applyBody]
  apply Flow.Linear.Gate.allowed
  intro _
  apply (inputs_effect ..).then_do
  rintro ⟨x,y⟩
  have hsum : Flow.Effect.Implements machine (plus x (text y))
      (fun u => Strings.Plus.add operations u x (text y)) :=
    fun {_ _ _} => plus_iff.trans Strings.Plus.add_iff.symm
  apply Flow.Linear.Gate.receiving (Flow.Linear.effect_of_implements hsum h)
  intro s t
  rfl

theorem applied_body {b self args h out t}
    (ran : Runs machine (call b self args) h out t) : Applied b h self args (out,t) := by
  rw [Flow.Linear.runs_iff,call_effect] at ran
  exact applied ran

end JsProof.Test262.StringPatternCallback.CallbackFlow
