import Test262HarnessCatchSequence

/-!
Three exception origins. The ArrayBuffer projection keeps only fresh identity and length. No primitive detachment takes place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessCatch
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

open Objects.Compound (Env.Record)
open Objects.Compound.Env (Context resolve read)

def context (strict : Bool) : Context TryCatch.State :=
  {TryCatch.context strict "$DETACHBUFFER" with referenceError := fun h =>
    let (id,t) := h.allocate {prototype := some 11}
    (.object id,t)}

/-- Identifier evaluation precedes argument evaluation. The missing name
uses ReferenceError.prototype (index 11), never Test262Error.prototype. -/
def absent (strict : Bool) : Action := fun h => do
  let ctx := context strict
  let (.normal none,t) ← resolve ctx h TryCatch.scopes | none
  let (.throwValue e,u) ← read ctx t none | none
  pure (.thrown e,u)

theorem unresolved {strict h e u} (ok : absent strict h = some (.thrown e,u)) :
    ∃ t, resolve (context strict) h TryCatch.scopes = some (.normal none,t) ∧
    read (context strict) t none = some (.throwValue e,u) := by
  obtain ⟨⟨r,t⟩,lookup,last⟩ := Assign.bind_some_iff.mp ok
  cases r <;> try cases last;done
  rename_i name
  cases name <;> try cases last;done
  obtain ⟨⟨r,v⟩,fault,eq⟩ := Assign.bind_some_iff.mp last
  cases r <;> cases eq
  exact ⟨_,lookup,fault⟩

structure Method where
  fn : ObjectId
  receiver : ObjectId
  arg : ObjectId
  helper : ObjectId
  message : Text

def realHost (strict : Bool) (m : Method) : Action := fun h => do
  guard (fetch strict "$DETACHBUFFER" h = some (.object m.helper))
  guard (fetch strict "ab" h = some (.object m.arg))
  guard (fetch false "$262" h = some (.object m.receiver))
  guard (property h (.object m.receiver) "detachArrayBuffer" = some (.object m.fn))
  let (e,t) ← AsyncSelf.failure strict m.message h
  pure (.thrown e,t)

theorem delegated {strict m h e t} (ok : realHost strict m h = some (.thrown e,t)) :
    fetch strict "$DETACHBUFFER" h = some (.object m.helper) ∧
    fetch strict "ab" h = some (.object m.arg) ∧
    fetch false "$262" h = some (.object m.receiver) ∧
    property h (.object m.receiver) "detachArrayBuffer" = some (.object m.fn) ∧
    AsyncSelf.failure strict m.message h = some (e,t) := by
  obtain ⟨_,fn,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,host,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,actual,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨x,u⟩,thrown,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨gate.mp fn,gate.mp arg,gate.mp host,gate.mp actual,thrown⟩

def buffer (strict : Bool) (h : World) : Option (ObjectId × World) := do
  let (id,t) := h.allocate {prototype := some 0,properties := [TryCatch.field "byteLength" (num 1)]}
  pure (id,← HarnessSelf.declare strict "ab" (.object id) t)

def stub (strict : Bool) (message : Text) : Option (Method × World) := do
  let (helper,h) := AsyncSelf.initial.allocate HarnessSelf.functionObject
  let h ← HarnessSelf.declare false "$DETACHBUFFER" (.object helper) h
  let (fn,h) := h.allocate HarnessSelf.functionObject
  let (destroy,h) := h.allocate HarnessSelf.functionObject
  let (host,h) := h.allocate {prototype := some 0,properties :=
    [TryCatch.field "detachArrayBuffer" (.object fn), TryCatch.field "destroy" (.object destroy)]}
  let h ← HarnessSelf.declare strict "$262" (.object host) h
  let (arg,t) ← buffer strict h
  pure (⟨fn,host,arg,helper,message⟩,t)

/-- For the empty conversion table, reading both absent properties succeeds.
Accessing values.forEach then fails before any callback invocation. The outer
helper appends a diagnostic to the same error. Its host-specific initial
message is abstracted by an arbitrary prefix. -/
def suffix := ascii " (Testing with Float64Array and makePassthrough.)"

def typed (strict : Bool) (pre : Text) : Action := fun h => do
  let (obj,t) := h.allocate {prototype := some 0}
  let (_,t) := t.allocate HarnessSelf.functionObject
  guard (property t (.object obj) "values" = some .undef)
  guard (property t (.object obj) "expected" = some .undef)
  let (e,t) ← AsyncSelf.makeError strict "TypeError" (some pre) t
  let .object id := e | none
  let (.normal true,u) ← Objects.set TryCatch.calls t id (key "message")
    (.primitive (.text (pre ++ suffix))) e t.nodes.length | none
  pure (.thrown e,u)

theorem rethrown {strict pre h e u} (ok : typed strict pre h = some (.thrown e,u)) :
    ∃ obj s t id, property s (.object obj) "values" = some .undef ∧
      property s (.object obj) "expected" = some .undef ∧
      AsyncSelf.makeError strict "TypeError" (some pre) s = some (e,t) ∧ e = .object id ∧
      Objects.set TryCatch.calls t id (key "message") (.primitive (.text (pre ++ suffix))) e
        t.nodes.length = some (.normal true,u) := by
  obtain ⟨_,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,t⟩,built,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest;done
  obtain ⟨⟨w,v⟩,set,eq⟩ := Assign.bind_some_iff.mp rest
  cases w <;> try cases eq;done
  rename_i flag
  cases flag <;> cases eq
  exact ⟨_,_,_,_,gate.mp a,gate.mp b,built,rfl,set⟩

end JsProof.Test262.HarnessCatch
