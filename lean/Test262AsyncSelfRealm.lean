import Test262HarnessSelf
import ObjectHasInstance
import Test262ResourceEffectLog

/-!
The host's genuine completion function and a test-local $DONE are distinct, even when both are callable. Preserve HarnessSelf's intrinsic, local and foreign error identities. The projection adds only the Array and Promise members observed here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

abbrev lex := AsyncFromSync.lexAll

def method (v : Nat) : Descriptor := .data (.object v) true false true

def initial : World :=
  let h := HarnessSelf.initial
  let global := (h.node 1).getD {}
  let global := ((global.put (key "Promise") (method 38)).put (key "globalThis") (method 1)).put
    (key "undefined") (.data .undef false false false)
  let a := (Arrays.build (some 0) 0 []).put (key "push") (method 36)
  let promise := ((HarnessSelf.ctor "Promise" 39).put (key "resolve") (method 40)).put
    (key "reject") (method 41)
  let proto := (HarnessSelf.back 38 0).put (key "then") (method 42)
  let fn := HarnessSelf.functionObject
  {(h.setNode 1 global) with nodes := (h.setNode 1 global).nodes ++
    [a,fn,fn,promise,proto,fn,fn,fn,fn]}

theorem array_push : property initial (.object 35) "push" = some (.object 36) := by rfl
theorem intrinsic : property initial (.object 38) "prototype" = some (.object 39) ∧
    property initial (.object 39) "then" = some (.object 42) := ⟨rfl,rfl⟩

def withDone (strict : Bool) (f : ObjectId) : Option World :=
  HarnessSelf.declare strict "$DONE" (.object f) initial

def absent (h : World) := Objects.search h 1 (key "$DONE") h.nodes.length

theorem no_flag : absent initial = some none := by rfl

def makeError (strict : Bool) (name : String) (msg : Option Text) (h : World) : Option (V × World) := do
  let ctor ← fetch strict name h
  let props := match msg with
    | none => []
    | some t => [TryCatch.field "message" (.primitive (.text t))]
  HarnessSelf.make h ctor props

def typeFailure (strict : Bool) (h : World) : Option (V × World) :=
  makeError strict "TypeError" none h

def failure (strict : Bool) (msg : Text) (h : World) : Option (V × World) :=
  makeError strict "Test262Error" (some msg) h

def instanceOps : HasInstance.Ops TryCatch.State where
  callable := fun _ i => HarnessSelf.callable (.object i) || i == 38
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun h i => Objects.get TryCatch.calls h i (key "prototype") (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def testInstance (h : World) (ctor e : V) : Option Bool := do
  let (.normal result,_) ← HasInstance.run instanceOps h ctor e | none
  pure result

theorem tested {h ctor e b} (ok : testInstance h ctor e = some b) :
    ∃ t, HasInstance.ResultOf instanceOps h ctor e (.normal b,t) := by
  obtain ⟨⟨r,t⟩,trace,last⟩ := Assign.bind_some_iff.mp ok
  cases r <;> cases last
  exact ⟨t,HasInstance.run_iff.mp trace⟩

def assertInstance (strict : Bool) (h : World) (name : String) (e : V) : Option Unit := do
  let ctor ← fetch strict name h
  let result ← testInstance h ctor e
  guard (returns .truth (flag result) .undef)

theorem asserted {strict h name e} (ok : assertInstance strict h name e = some ()) :
    ∃ ctor t, fetch strict name h = some ctor ∧
      HasInstance.ResultOf instanceOps h ctor e (.normal true,t) := by
  obtain ⟨ctor,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨result,instanceOf,guarded⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | false => cases guarded
  | true =>
    obtain ⟨t,seen⟩ := tested instanceOf
    exact ⟨ctor,t,found,seen⟩

def missingFlag := ascii "asyncTest called without async flag"
def wrongInput := ascii "asyncTest called with non-function argument"

end JsProof.Test262.AsyncSelf
