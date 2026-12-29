import Test262IteratorZipGateRealm

/-!
Gate inputs. Empty literals test successful construction without
iteration. Primitive collections and next-only records exercise early
rejection. Object mode arguments are never coerced, including wrappers
and objects whose conversion methods would throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto)
open IteratorDraft (base ctor arrayProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

inductive Sample where
  | primitive (datum : Datum)
  | symbol
  | plain
  | emptyArray
  | boxed (units : Text)
  | poison
  | bare (hasMethods : Bool)
  deriving Repr, Lean.ToExpr

def Sample.missing : Sample := .primitive .undef
def Sample.empty (keyed : Bool) : Sample := if keyed then .plain else .emptyArray

inductive Field where
  | omitted | raises | data (sample : Sample)
  deriving Repr, Lean.ToExpr

inductive Options where
  | raw (sample : Sample)
  | object (mode pad : Field)
  deriving Repr, Lean.ToExpr

def Options.absent := Options.raw .missing

inductive Expected where
  | normal
  | typeError
  | helper
  deriving Repr, Lean.ToExpr

inductive Trial where
  | typeof (s : Text)
  | proto
  | construct
  | invoke (source : Sample) (opts : Options) (expected : Expected)
  deriving Repr, Lean.ToExpr

structure Program where
  keyed : Bool
  trials : List Trial
  deriving Repr, Lean.ToExpr

def fresh (h : Memory) (obj : Object) : V × Memory :=
  let (id,t) := h.allocate obj
  (.object id,t)

def sample (h : Memory) : Sample → V × Memory
  | .primitive d => (.primitive d,h)
  | .symbol => (.symbol 2,h)
  | .plain => fresh h root
  | .emptyArray => fresh h array
  | .boxed s => fresh h {prototype := some stringProto,properties :=
      (Assign.lengthKey,.data (num s.length) false false false)::Assign.stringEntries 0 s}
  | .poison => fresh h {root with properties :=
      [(key "toString",.fresh (.object makeThrow)),(key "valueOf",.fresh (.object makeThrow)),
       (.symbol 1,.fresh (.object makeThrow))]}
  | .bare false => fresh h {}
  | .bare true =>
    let (n,t) := h.allocate routine
    let (r,u) := t.allocate routine
    fresh u {properties := [(nextKey,.data (.object n) false false false),
      (returnKey,.data (.object r) false false false)]}

def addField (k : Key) (o : Object) (h : Memory) : Field → Object × Memory
  | .omitted => (o,h)
  | .raises => (o.put k (.accessor (some makeThrow) none true true),h)
  | .data x =>
    let (val,t) := sample h x
    (o.put k (.fresh val),t)

def prepare (h : Memory) : Options → V × Memory
  | .raw x => sample h x
  | .object mode pad =>
    let (obj,t) := addField Zip.modeKey root h mode
    let (obj,u) := addField Zip.paddingKey obj t pad
    fresh u obj

def helper (h : Memory) : Answer :=
  let (v,t) := fresh h {prototype := some helperProto}
  (.normal v,t)

def evaluate (keyed : Bool) (h : Memory) (src options : V) : Option Answer := do
  let checked ← Zip.configure hooks h src options
  checked.bind fun cfg t => do
    if keyed then
      let out ← Zip.keyedLanes hooks (Zip.ordinary hooks) symbol cfg t
      out.bind fun _ u => some (helper u)
    else
      let out ← Zip.arrayLanes hooks symbol 1 cfg t
      out.bind fun _ u => some (helper u)

def invoke (keyed : Bool) (src : Sample) (opts : Options) : Option Answer :=
  let (v,t) := sample realm src
  let (o,u) := prepare t opts
  evaluate keyed u v o

theorem before_options (keyed : Bool) (src o : V) (h : Memory)
    (primitive : ∀ i, src ≠ .object i) : evaluate keyed h src o = some (.typeError,h) := by
  rw [evaluate,Zip.reject_first _ _ _ primitive]
  rfl

theorem mode_object (keyed : Bool) (src opts id : ObjectId) (h t : Memory)
    (read : Get hooks.call h opts Zip.modeKey (.object opts) h.nodes.length (.normal (.object id),t)) :
    evaluate keyed h (.object src) (.object opts) = some (.typeError,t) := by
  rw [evaluate,Zip.invalid_mode (ops := hooks) read rfl]
  rfl

end JsProof.Test262.IteratorZipGate
