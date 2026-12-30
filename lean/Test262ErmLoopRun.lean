import Test262ErmLoopWalk

/-!
The trailing push is outside the loop. Its numeric return length is checked in addition to the actual elements of both arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLoop
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


open ErmFlow (acquire Registered registered)
open ResourceEffect (lookup ref)

def effects : Header → List Task
  | .counter => [.dispose 0,.dispose 0,.dispose 0,.observe]
  | _ => [.dispose 0,.dispose 0,.observe]

def observations (p : Program) : List ResourceEffect.Source :=
  p.expected.map fun x => .constant x.value

def start :=
  ErmLocal.runLocal .async ["disposed","i"] [.variableDef "disposed" .array] ErmOrder.root.2.world

def run (p : Program) : Option State := do
  let f ← start
  let h ← traverse f.env (store {world := f.heap}) p.header
  let (len,u) ← ResourceEffect.Log.run f.env (resume h).world "disposed" (some p.afterLoop.value)
  guard (len = num p.expected.length)
  let t ← ResourceEffect.compare ⟨f.env,u⟩ false "disposed" (observations p)
  let s ← ErmAbrupt.done {(resume h) with world := t.heap}
  guard (s.executed = effects p.header)
  pure s

structure Execution (p : Program) (s : State) : Prop where
  traces : ∃ f h u t q, start = some f ∧
    Traversed f.env (store {world := f.heap}) p.header h ∧
    ResourceEffect.Log.run f.env (resume h).world "disposed" (some p.afterLoop.value) =
      some (num p.expected.length,u) ∧
    ResourceEffect.compare ⟨f.env,u⟩ false "disposed" (observations p) = some t ∧
    settle {(resume h) with world := t.heap} 0 = some q ∧ ResourceQueue.Executes q s
  clean : ErmAbrupt.Clean s
  ordering : s.executed = effects p.header

theorem executed {p s} (ok : run p = some s) : Execution p s := by
  rw [run] at ok
  obtain ⟨f,before,rest⟩ := (Assign.bind_some_iff (x := start)).mp ok
  obtain ⟨h,walk,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨len,u⟩,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,count,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,complete,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,order,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  rw [gate.mp count] at write
  obtain ⟨q,settled,signal,clean⟩ := ErmAbrupt.completed complete
  exact ⟨⟨f,h,u,t,q,before,traversed walk,write,read,settled,signal⟩,clean,gate.mp order⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmLoop
