import Test262GeneratorAwaitFrame

/-!
The Script binding for C becomes available after its static
initializer finishes. Named expressions in the binding-only branch
are evaluated and discarded. Neither the binding nor its formal
runs a body. In the reference branch the default assignment precedes
the body, with one suspension between them for generators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn generatorBase functionProto link prototypeObject)
open LiteralMethod (initial read save record globalId)

def named (star : Bool) : Layout :=
  reserve (StaticArrow.prepare initial).heap (.ofStar star) "await" 1 true .empty

def complete (outer : StaticArrow.Static LiteralMethod.Memory) (h : World) :=
  save h "C" (.object outer.classInfo.ctor)

def binding (star : Bool) : Option World := do
  let f := named star
  let name ← LiteralMethod.value f.heap f.id (key "name")
  let arity ← LiteralMethod.value f.heap f.id (key "length")
  guard (decide (name = str "await"))
  guard (decide (arity = num 1))
  return complete (StaticArrow.prepare initial) f.heap

theorem untouched (star : Bool) :
    binding star = some (complete (StaticArrow.prepare initial) (named star).heap) ∧
    (named star).heap.extra.events = [] ∧ read (named star).heap "await" = none ∧
    read (named star).heap "C" = none := by
  cases star <;> exact ⟨rfl,rfl,rfl,rfl⟩

def globals (v : V) : World :=
  save (save (save initial "await" v) "fromParam" .undef) "fromBody" .undef

def inBlock (kind : Form) (v : V) : Layout :=
  reserve (StaticArrow.prepare (globals v)).heap kind "" 0 true .reference

def runBlock (kind : Form) (v : V) : Option World := do
  let (_,h) ← usingFrame (inBlock kind v) kind
  return complete (StaticArrow.prepare (globals v)) h

def phases (kind : Form) : List LiteralMethod.Phase :=
  if kind.star then [.parameter,.suspend,.body] else [.parameter,.body]

structure Seen where
  first : V
  last : V
  events : List LiteralMethod.Phase

def observe (h : World) : Option Seen := do
  let a ← read h "fromParam"
  let b ← read h "fromBody"
  return ⟨a,b,h.extra.events⟩

def reference (kind : Form) (v : V) : Option Seen := do observe (← runBlock kind v)

theorem order (kind : Form) (v : V) :
    reference kind v = some ⟨v,v,phases kind⟩ := by
  cases kind <;> rfl

theorem outside (kind : Form) (v : V) :
    (do read (← runBlock kind v) "await") = some v ∧
    (do read (← runBlock kind v) "C") =
      some (.object (StaticArrow.prepare (globals v)).classInfo.ctor) := by
  cases kind <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.GeneratorAwait
