import Test262ErmUseState
import Test262ErmLocalReject

/-!
Malformed disposal methods are distinguished from a missing argument binding. A use call needs a value for its argument before it can check the receiver's closed state.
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

def Invalid.literal (p : Invalid) : Object :=
  (ResourceStack.plain.put (key "value") (.fresh (num p.value))).put
    (.symbol 0) (.fresh p.data.value)

def prepare (p : Invalid) (h : World) : Option (Frame × Nat) := do
  let f ← runLocal .sync ["stack","disposable"] [stack .sync] h
  guard (load .sync f.heap 2 "Symbol" = some (.object 19))
  guard (load .sync f.heap 19 "dispose" = some (.symbol 0))
  guard (load .sync f.heap 2 "undefined" = some .undef)
  let (obj,t) := f.heap.allocate p.literal
  let u ← ResourceEffect.assign {f with heap := t} "disposable" (.object obj)
  pure (u,obj)

theorem prepared {p h f obj} (ok : prepare p h = some (f,obj)) :
    ∃ s t, runLocal .sync ["stack","disposable"] [stack .sync] h = some s ∧
      Reads .sync s.heap 2 "Symbol" (.object 19) ∧ Reads .sync s.heap 19 "dispose" (.symbol 0) ∧
      Reads .sync s.heap 2 "undefined" .undef ∧ s.heap.allocate p.literal = (obj,t) ∧
      ResourceEffect.assign {s with heap := t} "disposable" (.object obj) = some f := by
  obtain ⟨s,begun,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sym,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,dispose,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,undef,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,write,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨s,_,begun,load_iff.mp (gate.mp sym),load_iff.mp (gate.mp dispose),
    load_iff.mp (gate.mp undef),rfl,write⟩

def invalid (p : Invalid) (h : World) : Option World := do
  guard (load .sync h 2 "TypeError" = some (.object 20))
  let (f,v) ← prepare p h
  let i ← resolve f "stack" "use"
  guard (ResourceEffect.ref f.env f.heap "disposable" = some v)
  guard (f.heap.extra.stacks i = some (.sync,.pending []))
  let (.typeError,t) ← Resources.prepare (hooks f.env) .sync (.use (.object v)) f.heap | none
  pure t

def Invalid.Refused (p : Invalid) (h t : World) : Prop :=
  Reads .sync h 2 "TypeError" (.object 20) ∧
  ∃ f v i, prepare p h = some (f,v) ∧ resolve f "stack" "use" = some i ∧
    ResourceEffect.ref f.env f.heap "disposable" = some v ∧ f.heap.extra.stacks i = some (.sync,.pending []) ∧
    Resources.register (hooks f.env) .sync (.object i) (.use (.object v)) f.heap =
      some (.error (.builtin .typeError),t)

theorem refused {p h t} (ok : invalid p h = some t) : Invalid.Refused p h t := by
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,v⟩,binding,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,slot,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,u⟩,bad,last⟩ := Assign.bind_some_iff.mp rest
  cases r <;> cases last
  refine ⟨load_iff.mp (gate.mp ctor), f,v,i,binding,read,gate.mp arg,gate.mp slot,?_⟩
  rw [Resources.register,Resources.openStack,Resources.own (gate.mp slot)]
  change (Resources.prepare (hooks f.env) .sync (.use (.object v)) f.heap).bind _ = _
  rw [bad]
  rfl

def reference (arg : String) (names : List String) (h : World) : Option World := do
  let f ← runLocal .sync ["stack"] [stack .sync,.close "stack" false] h
  let i ← resolve f "stack" "use"
  guard (f.heap.extra.stacks i = some (.sync,.disposed))
  ErmAdopt.unresolved arg ["stack"] names f.heap

def BeforeCall (arg : String) (names : List String) (h t : World) : Prop :=
  ∃ f i, runLocal .sync ["stack"] [stack .sync,.close "stack" false] h = some f ∧
    resolve f "stack" "use" = some i ∧ f.heap.extra.stacks i = some (.sync,.disposed) ∧
    ErmAdopt.Unresolved arg ["stack"] names f.heap t

theorem before_call {arg names h t} (ok : reference arg names h = some t) :
    BeforeCall arg names h t := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,slot,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,i,init,read,gate.mp slot,ErmAdopt.early last⟩

end JsProof.Test262.ErmUse
