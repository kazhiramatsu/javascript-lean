import Test262EvalPreflightGate
import Test262AnnexPropertyHeap
import Test262EvalScopesForms

/-!
ES2025 §9.1.1.4.17. Eval uses deletable bindings. A fresh or configurable function property receives a full data descriptor, a fixed property only a value. Execute the subsequent Set separately on the actual global receiver, then check projection back to the source state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

def project (s : State) (h : DescriptorScripts.Store) : Option State := do
  let g ← h.node globalId
  guard (h.extra.invalid = false)
  let t := {s with globals := g}
  guard (h.nodes = (view t).nodes)
  pure t

structure Projection (s : State) (h : DescriptorScripts.Store) (t : State) : Prop where
  globalNode : h.node globalId = some t.globals
  valid : h.extra.invalid = false
  frame : t = {s with globals := t.globals}
  exactHeap : h.nodes = (view t).nodes

theorem project_iff {s h t} : project s h = some t ↔ Projection s h t := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    cases ok
    exact ⟨a,allowed b,rfl,allowed c⟩
  · intro ok
    refine repack ok.globalNode (repack (permit ok.valid) (repack (permit ?_) ?_))
    · rw [← ok.frame]
      exact ok.exactHeap
    · exact congrArg some ok.frame.symm

def write (s : State) (x : String) (v : V) : Option State := do
  let h := view s
  let (.normal true,u) ← Objects.set DescriptorScripts.invoke h globalId (key x)
    v self h.nodes.length | none
  project s u

def Written (s : State) (x : String) (v : V) (t : State) :=
  ∃ u, Objects.Set DescriptorScripts.invoke (view s) globalId (key x) v self
    (view s).nodes.length (.normal true,u) ∧ Projection s u t

theorem write_iff {s x v t} : write s x v = some t ↔ Written s x v t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,result,ok⟩ := unpack ok
    cases c with
    | normal b =>
      cases b with
      | true => exact ⟨u,Objects.set_iff.mpr result,project_iff.mp ok⟩
      | false => cases ok
    | _ => cases ok
  · rintro ⟨_,ran,ok⟩
    exact repack (Objects.set_iff.mp ran) (project_iff.mpr ok)

theorem Written.frame {s x v t} (ok : Written s x v t) :
    t = {s with globals := t.globals} :=
  let ⟨_,_,w⟩ := ok
  w.frame

def redefining (g : Object) (x : String) : Bool :=
  match g.own (key x) with
  | none => true
  | some prior => prior.configurable

def fields (g : Object) (x : String) (v : V) : Fields :=
  if redefining g x then .full (.fresh v) else {value := some v}

def publish (x : String) (s : State) (v : V) : Option State := do
  let g ← Objects.Properties.define s.globals (key x) (fields s.globals x v)
  let t ← write {s with globals := g} x v
  guard (t.globals.own (key x) = some (.data v true true (redefining s.globals x)))
  pure t

structure Published (x : String) (s : State) (v : V) (t : State) : Prop where
  installed : ∃ g, Applied s.globals (key x) (fields s.globals x v) g ∧
    Written {s with globals := g} x v t
  visible : t.globals.own (key x) = some (.data v true true (redefining s.globals x))

theorem publish_iff {x s v t} : publish x s v = some t ↔ Published x s v t := by
  constructor
  · intro ok
    obtain ⟨g,defined,ok⟩ := unpack ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,visible,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨g,Objects.Properties.define_iff.mp defined,write_iff.mp ran⟩,allowed visible⟩
  · intro ok
    obtain ⟨_,defined,ran⟩ := ok.installed
    exact repack (Objects.Properties.define_iff.mpr defined)
      (repack (write_iff.mpr ran) (repack (permit ok.visible) rfl))

theorem Published.frame {x s v t} (ok : Published x s v t) :
    t = {s with globals := t.globals} :=
  let ⟨_,_,w⟩ := ok.installed
  w.frame

theorem Published.fixed {x s v t prior} (ok : Published x s v t)
    (present : s.globals.own (key x) = some (.data prior true true false)) :
    fields s.globals x v = {value := some v} ∧
      t.globals.own (key x) = some (.data v true true false) := by
  have old : redefining s.globals x = false := by rw [redefining,present]; rfl
  exact ⟨by rw [fields,old]; rfl,by rw [ok.visible,old]⟩

theorem Published.configurable {x s v t} (ok : Published x s v t)
    (newSlot : redefining s.globals x = true) :
    fields s.globals x v = .full (.fresh v) ∧
      t.globals.own (key x) = some (.fresh v) :=
  ⟨by rw [fields,ite_eq_left newSlot],by rw [ok.visible,newSlot]; rfl⟩

end JsProof.Test262.EvalGlobal
