import Test262ProxyDelegateCall
import ObjectArrayFromWrites
import ObjectIteratorResult

/-!
The generator body does not read its receiver at call time.
The first resume reads this.foo and the next reads the activation
argument. Array.from drives the real shared pull, define and length
machine on the resulting generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)
open Iteration

def iterable : Object := {prototype := some objectProto,properties :=
  [(.symbol iteratorSymbol,.data (.object iteratorFn) true false true),
    hidden "next" (.object nextFn) true]}

def generatorRealm (entry : Entry) (x : Nat) : Memory :=
  ProxyForward.initial {} (fn functionProto "sum" 1) .absent entry (record x) plain plain
    [fn functionProto "Array" 1,plain,plain,plain,iterable,fn functionProto "" 0,
      fn functionProto "next" 1]

def startGen : BoundForward.Call State := fun h i self args => do
  guard (i = targetId ∧ h.extra.seq.isNone = true)
  let [arg] := args | none
  let (id,t) := h.allocate {prototype := some generatorProto}
  let frame : Frame := {id,receiver := self,arg}
  return (.normal (.object id),{t with extra := {t.extra with seq := some frame}})

def locate (h : Memory) (i : ObjectId) : Generator.Slots Unit Frame :=
  match h.extra.seq with
  | none => .noState
  | some g => if i = g.id then .present () g.phase g else .noState

def mark (h : Memory) (g : Frame) : Memory := {h with extra := {h.extra with seq := some g}}

def emit (h : Memory) (g : Frame) (v : V) (done : Bool) : Returned :=
  let (i,t) := IteratorResult.create (mark h g) objectProto v done
  (.normal (.object i),t)

def execute (h : Memory) (atGen : Generator.Located Frame) : Option Returned := do
  let g := atGen.context
  let t := mark h {g with phase := .executing}
  match g.pc with
  | .initial =>
    let .object self := g.receiver | none
    let val ← readV t self (key "foo")
    return emit t {g with pc := .first,phase := .suspendedYield} val false
  | .first => return emit t {g with pc := .second,phase := .suspendedYield} g.arg false
  | .second => return emit t {g with pc := .closed,phase := .completed} .undef true
  | .closed => none

def generator : Generator.Steps Unit Frame Memory V where
  slot := locate
  done h g := some (emit h g.context .undef true)
  start := execute

def genCall : Calls State := fun i self args h =>
  if args = [] then
    if i = iteratorFn then (.normal self,h)
    else if i = nextFn then (Generator.resume generator h () self).getD (.typeError,h)
    else (.typeError,h)
  else (.typeError,h)

theorem successful_next {h self v t} (ok : genCall nextFn self [] h = (.normal v,t)) :
    Generator.Resumed generator h () self (.normal v,t) := by
  apply Generator.resume_iff.mp
  change (Generator.resume generator h () self).getD (.typeError,h) = (.normal v,t) at ok
  cases hit : Generator.resume generator h () self with
  | none => rw [hit] at ok; cases ok
  | some result => rw [hit] at ok; exact congrArg some ok

def copyOps : ArrayFrom.Ops State where
  hooks := {call := genCall, callable := fun _ i => decide (i = iteratorFn ∨ i = nextFn)}
  length _ _ := none
  construct h value size := if value = .object baseId then ArrayFrom.arrayTarget arrayProto h size else none
  define := ArrayFrom.arrayDefine
  finish := ArrayFrom.arrayLength

def consumer (id : ObjectId) : ArrayFrom.Context :=
  {constructor := .object baseId, items := .object id,symbol := iteratorSymbol}

def completed (state : State) : Bool :=
  match state.seq with
  | some ⟨_,_,_,.closed,.completed⟩ => true
  | _ => false

def gather (h : Memory) (arg width : Nat) : Option (List V) := do
  let (.normal (.object g),t) ← reflect startGen h (.object contextId) [num arg] | none
  let out ← ArrayFrom.run (consumer g) copyOps 28 t .start
  let .normal (.object i) := out.status | none
  guard (completed out.heap.extra)
  dense out.heap i width

theorem gathered {h arg width vals}
    (proved : gather h arg width = some vals) :
    ∃ g t out i,
      reflect startGen h (.object contextId) [num arg] = some (.normal (.object g),t) ∧
      ArrayFrom.Runs (consumer g) copyOps t .start out ∧
      out.status = .normal (.object i) ∧ completed out.heap.extra = true ∧
      dense out.heap i width = some vals := by
  obtain ⟨⟨tag,t⟩,started,tail⟩ := unpack proved
  cases tag with
  | normal item =>
    cases item with
    | object g =>
      obtain ⟨out,ran,rest⟩ := unpack tail
      split at rest
      next i done =>
        obtain ⟨_,ok,read⟩ := unpack rest
        exact ⟨g,t,out,i,started,ArrayFrom.sound ran,done,guarded ok,read⟩
      next => cases rest
    | _ => cases tail
  | _ => cases tail
end JsProof.Test262.ProxyDelegate
