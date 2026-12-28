import Test262ArrowEnvironmentPut

/-!
Calling an arrow first checks the function identity and installed code.
With an object environment present, the selected binding has to be the
one provided by the object, including the unscopables check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

def body (w : World) (strict : Bool) : Body → Option (Objects.Completion V × World)
  | .receiver => some (.normal w.scope.receiver,w)
  | .again source => do
    let .body false .receiver ← decode source | none
    let (v,t) ← direct localStep 8 w strict source
    pure (.normal v,t)
  | .name owner => do
    let (v,t) ← w.read strict "a" owner
    pure (.normal v,t)
  | .writeFoo n => put w strict n
  | .parameter => defaultBody w strict

def invoke (w : World) (callee : V) : Option (Objects.Completion V × World) := do
  let a ← w.latest
  guard (callee = .object a.id)
  guard (w.scope.heap.node a.id = some a.body.node)
  let (result,t) ← body (a.activate w) a.strict a.body
  pure (result,t.restore w.scope)

theorem invoke_iff {w callee result u} :
    invoke w callee = some (result,u) ↔
      ∃ a t, w.latest = some a ∧ callee = .object a.id ∧
        w.scope.heap.node a.id = some a.body.node ∧
        body (a.activate w) a.strict a.body = some (result,t) ∧ u = t.restore w.scope := by
  constructor
  · intro ok
    obtain ⟨a,live,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,step,ok⟩ := unpack ok
    cases ok
    exact ⟨a,t,live,allowed same,allowed node,step,rfl⟩
  · rintro ⟨a,t,live,same,node,step,rfl⟩
    exact repack live (repack (permit same) (repack (permit node) (repack step rfl)))

theorem reads_with {w callee c u a}
    (ok : invoke w callee = some (c,u)) (live : w.latest = some a)
    (captured : a.body = .name withScope) :
    ∃ v t, c = .normal v ∧ Reads (a.activate w) a.strict "a" withScope v t ∧
      u = t.restore w.scope := by
  obtain ⟨b,t,stored,_,_,step,rfl⟩ := invoke_iff.mp ok
  cases Option.some.inj (stored.symm.trans live)
  rw [captured] at step
  obtain ⟨⟨v,h⟩,look,step⟩ := unpack step
  cases step
  exact ⟨v,_,rfl,reads_iff.mp look,rfl⟩

theorem lexical_receiver {w callee c u a}
    (ok : invoke w callee = some (c,u)) (live : w.latest = some a)
    (captured : a.body = .receiver) :
    c = .normal a.receiver ∧ u = w := by
  obtain ⟨b,t,stored,_,_,step,rfl⟩ := invoke_iff.mp ok
  cases Option.some.inj (stored.symm.trans live)
  rw [captured] at step
  cases step
  exact ⟨rfl,rfl⟩

def makeWith (w : World) : Option (V × World) := do
  let s := w.scope.bind 9 "a" withObject
  let t ← ({w with scope := s} : World).readObject false "a" (.frame 9) withObject
  let block := {t with scope := {t.scope with chain := withScope :: t.scope.chain}}
  pure (({block with scope := block.scope.frame 13} : World).create false (.name withScope))

theorem makeWith_kept {w v u} (ok : makeWith w = some (v,u)) :
    ∃ t a, Reads {w with scope := w.scope.bind 9 "a" withObject} false "a"
        (.frame 9) withObject t ∧ u.latest = some a ∧ v = .object a.id ∧
      a.body = .name withScope ∧ a.chain = .frame 13 :: withScope :: w.scope.chain := by
  obtain ⟨t,target,ok⟩ := unpack ok
  cases ok
  have resolved := readObject_iff.mp target
  obtain ⟨h,_,rfl⟩ := resolved
  exact ⟨_,_,readObject_iff.mp target,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ArrowEnvironment
