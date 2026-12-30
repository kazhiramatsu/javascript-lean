import Test262ErmCombinedConstruction

/-!
One heap across the nine regions. A missing method is a TypeError during acquisition, before initialization or any subsequent statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


def Without.literal (p : Without) : ResourceEffect.Literal :=
  ⟨some ("value",num p.value),[]⟩

def absent (p : Without) (h : World) : Option World := do
  guard (load .sync h 2 "TypeError" = some (.object 20))
  let f ← start ["x"] h
  let (.object i,u) ← ResourceEffect.literal f p.literal | none
  let (.typeError,t) ← Resources.select (hooks u.env) .sync (.object i) u.heap | none
  pure t

def Rejected (p : Without) (h t : World) : Prop :=
  Reads .sync h 2 "TypeError" (.object 20) ∧
    ∃ f i u, start ["x"] h = some f ∧ ResourceEffect.literal f p.literal = some (.object i,u) ∧
      Resources.select (hooks u.env) .sync (.object i) u.heap = some (.typeError,t) ∧
      ∀ prior : V, UsingRun.dispose u.env .sync [] (.error prior) t = some (.error prior,t)

theorem rejected {p h t} (ok : absent p h = some t) : Rejected p h t := by
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,u⟩,obj,rest⟩ := Assign.bind_some_iff.mp rest
  cases v <;> try cases rest; done
  obtain ⟨⟨r,a⟩,selection,last⟩ := Assign.bind_some_iff.mp rest
  cases r <;> cases last
  exact ⟨load_iff.mp (gate.mp ctor),f,_,u,init,obj,selection,fun _ => rfl⟩

theorem unreachable (p : Without) (h : World) (n : Nat) :
    absent {p with unreachable := n} h = absent p h := rfl

def run (p : Program) : Option World := do
  let a ← block p.block ErmSync.realm
  let b ← cycle p.counting a
  let c ← cycle p.keys b
  let d ← cycle p.elements c
  let e ← body p.body d
  let f ← generator p.generator e
  let g ← staticBlock p.staticBody f
  let i ← derivedBody p.base g
  absent p.absent i

def Execution (p : Program) (t : World) : Prop :=
  ∃ a b c d e f g i, Block p.block ErmSync.realm a ∧ Traversal p.counting a b ∧
    Traversal p.keys b c ∧ Traversal p.elements c d ∧ Body p.body d e ∧
    Generated p.generator e f ∧ StaticDone p.staticBody f g ∧ DerivedDone p.base g i ∧
    Rejected p.absent i t

theorem executed {p h} (ok : run p = some h) : Execution p h := by
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,third,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,fourth,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨e,fifth,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨f,sixth,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨g,seventh,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,eighth,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,b,c,d,e,f,g,i,blocked first,cycled second,cycled third,cycled fourth,
    called fifth,generated sixth,static_first seventh,base_after_close eighth,rejected last⟩

def Runs (p : Program) := ∃ h, run p = some h ∧ Execution p h
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmCombined
