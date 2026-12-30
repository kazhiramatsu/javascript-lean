import Test262ErmUseErrors

/-!
All cases share one heap. Each assertion consumes its own call and the final catch sees a fresh wrapper around the same two thrown values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmUse
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)
open ErmLocal (HookData)

open ErmExceptions (Fresh failing fail release released check)

def operations (p : Fresh) : List ResourceEffect.Op :=
  [stack .sync,.variableDef "disposable" (.init (.fresh (failing p.value none))),
    useName "disposable"]

def one (p : Fresh) (h : World) : Option World := do
  let f ← runLocal .sync ["stack","disposable"] (operations p) h
  let i ← resolve f "stack" "dispose"
  let (.normal es,u) := Resources.beginDispose .sync (.object i) f.heap | none
  let (e,t) ← release ⟨f.env,es,.ok .undef,u⟩ (fail p.message f.env)
  check t e "Test262Error" 34
  pure t

def One (p : Fresh) (h t : World) : Prop :=
  ∃ init f i es u e, ErmLocal.frame .sync ["stack","disposable"] h = some init ∧
    ResourceEffect.Trace (operations p) init f ∧
    resolve f "stack" "dispose" = some i ∧
    Resources.beginDispose .sync (.object i) f.heap = (.normal es,u) ∧
    Resources.Drained (A := V) 39 (fail p.message f.env) es (.ok .undef) u (.error (.object e),t) ∧
    check t e "Test262Error" 34 = some ()

theorem single {p h t} (ok : one p h = some t) : One p h t := by
  obtain ⟨f,body,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨init,start,trace⟩ := local_trace body
  obtain ⟨i,read,rest⟩ := Assign.bind_some_iff.mp rest
  cases closed : Resources.beginDispose .sync (.object i) f.heap with
  | mk r u =>
    rw [closed] at rest
    cases r <;> try cases rest; done
    obtain ⟨⟨e,v⟩,abrupt,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨⟩,caught,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨init,f,i,_,u,e,start,trace,read,closed,released abrupt,caught⟩

def run (p : Program) : Option World := do
  guard (ErmAdopt.unique p.names)
  let h ← around p.left (.primitive .null) ErmSync.realm
  let t ← around p.right .undef h
  let a ← ErmAdopt.reject (ErmAdopt.invalid "use" [p.primitive]) t
  let b ← logged p.normal false a
  let c ← invalid p.first b
  let d ← invalid p.second c
  let e ← invalid p.third d
  let f ← logged p.again true e
  let g ← reference p.missing p.names f
  let k ← one p.single g
  ErmExceptions.pair .stack p.both k

def Execution (p : Program) (z : World) : Prop :=
  ErmAdopt.unique p.names = true ∧
  ∃ h t a b c d e f g k,
    Around.Passed p.left (.primitive .null) ErmSync.realm h ∧ Around.Passed p.right .undef h t ∧
    ErmAdopt.Denied (ErmAdopt.invalid "use" [p.primitive]) t a ∧
    Logged.Passed p.normal false a b ∧ Invalid.Refused p.first b c ∧
    Invalid.Refused p.second c d ∧ Invalid.Refused p.third d e ∧
    Logged.Passed p.again true e f ∧ BeforeCall p.missing p.names f g ∧
    One p.single g k ∧ ErmExceptions.Twice .stack p.both k z

theorem executed {p z} (ok : run p = some z) : Execution p z := by
  obtain ⟨_,unique,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,num,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,normal,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨e,three,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨f,again,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨g,missing,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨k,thrown,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp unique,h,t,a,b,c,d,e,f,g,k,ignored (.inr rfl) left,ignored (.inl rfl) right,
    ErmAdopt.denied num,pushed normal,refused one,refused two,refused three,pushed again,
    before_call missing,single thrown,ErmExceptions.repeated last⟩

def Runs (p : Program) := ∃ h, run p = some h ∧ Execution p h
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmUse
