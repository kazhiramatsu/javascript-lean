import Test262CallCaptureRead

/-!
Name environments, declarations and escaped closures. Frame zero is the immutable name cell for the function expression. Frame one holds top-level vars and also lexical declarations in strict mode. In sloppy code the separate lexical frame is two. An invoked probe receives a fresh scope starting at three. Captured environments retain cell addresses while lookups read the current store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallCapture
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open EvalCells (Scope Store root top readValue read_iff_value)

def name (named : Bool) := if named then "n" else "x"
def destination (named : Bool) (body : Declaration) :=
  if named then (if body.lexicalSlot then "probeInside" else "probeBody") else "probe"

def global (s : Store) (id : String) (value : V) : Store :=
  let g := s.script.globals.put (key id) (.data value true true false)
  {s with script := {s.script with globals := g}}

def allocate (s : Store) (label : String) : Nat × Store :=
  let (i,w) := s.script.functions.fresh .ordinary
    (GeneratorMeta.fn GeneratorMeta.functionProto label 0)
  (i,{s with script := {s.script with functions := w}})

theorem fresh (s : Store) (label : String) :
    let (i,t) := allocate s label
    s.script.functions.heap.node i = none ∧
      t.script.functions.heap.node i = some (GeneratorMeta.fn GeneratorMeta.functionProto label 0) ∧
      t.script.functions.role i = .ordinary ∧ t.memory = s.memory ∧
      t.script.globals = s.script.globals := by
  dsimp only
  refine ⟨Objects.Heap.allocate_fresh s.script.functions.heap
    (GeneratorMeta.fn GeneratorMeta.functionProto label 0),Objects.Heap.node_allocate _ _,?_,rfl,rfl⟩
  change ((s.script.functions.mark s.script.functions.heap.nodes.length .ordinary).role
    s.script.functions.heap.nodes.length) = _
  change GeneratorMeta.slot s.script.functions.heap.nodes.length
    ((s.script.functions.heap.nodes.length,GeneratorMeta.Role.ordinary)::s.script.functions.slots) = _
  rw [GeneratorMeta.slot,ite_eq_left rfl]

def extent (named : Bool) : Scope := if named then [.frame 0,root] else top

def activation (strict : Bool) (start : Nat) (outer : Scope) : Scope :=
  if strict then .frame start::outer else .frame (start+1)::.frame start::outer

def owner (strict : Bool) (d : Declaration) :=
  if d.lexicalSlot && !strict then 2 else 1

structure Closure where
  id : Nat
  name : String
  strict : Bool
  capture : Scope
  origin : Env.Record

def Closure.read (c : Closure) (s : Store) :=
  readValue s (activation c.strict 3 c.capture) c.origin c.name

def Closure.Invoked (c : Closure) (s : Store) (v : V) :=
  s.script.functions.role c.id = .ordinary ∧
  ∃ t, Env.Resolves (EvalCells.context c.name) s.heap (activation c.strict 3 c.capture)
      (.normal (some c.origin),t) ∧
    Env.read (EvalCells.context c.name) t (some c.origin) = some (.normal (c.origin,v),s.heap)

theorem Closure.invoked {c : Closure} {s : Store} {v : V} :
    c.Invoked s v ↔ s.script.functions.role c.id = .ordinary ∧ c.read s = some v :=
  and_congr_right fun _ => read_iff_value.symm

def initial (named : Bool) (outer : Text) (body : Declaration) : Store :=
  let s := global (global {} (name named) .undef) (destination named body) .undef
  if named then global (global (global s "func" .undef) "probeBefore" .undef) "n" (text outer)
  else s

def close (s : Store) (dst : String) (strict : Bool) (x : String)
    (capture : Scope) (origin : Env.Record) : Closure × Store :=
  let (i,t) := allocate s dst
  (⟨i,x,strict,capture,origin⟩,global t dst (.object i))

def bodyStart (s : Store) (named : Bool) : Store :=
  let (i,t) := allocate s (if named then "n" else "")
  if named then (global t "func" (.object i)).reserve 0 "n" (.object i) else t

def instantiate (s : Store) (strict : Bool) (x : String) (d : Declaration) : Store :=
  match d with
  | .variable none => s.reserve 1 x .undef
  | .variable (some v) => (s.reserve 1 x .undef).reserve 1 x (text v)
  | .lexical v => s.reserve (owner strict d) x (text v)

def inner (s : Store) (strict named : Bool) (d : Declaration) :=
  let t := instantiate (bodyStart s named) strict (name named) d
  close t (destination named d) strict (name named) (activation strict 1 (extent named))
    (.frame (owner strict d))

structure ResultState where
  store : Store
  enclosed : Closure
  original : Option Closure

def run (strict named : Bool) (outer : Text) (d : Declaration) : ResultState :=
  let s := initial named outer d
  if named then
    let (first,t) := close s "probeBefore" strict "n" top root
    let (second,u) := inner t strict true d
    ⟨u,second,some first⟩
  else
    let (later,t) := inner s strict false d
    ⟨global t "x" (text outer),later,none⟩

end JsProof.Test262.CallCapture
