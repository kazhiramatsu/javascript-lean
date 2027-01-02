import Test262StringReplacePlainBody

/-! Distinct allocation points for inline function expressions and
hoisted function declarations. Names used by the fragment are fresh
own properties of the disposable Script global environment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open StringPatternBorrow (initial)
open PrimitiveHome (key)

def node (name : String) (i : ObjectId) := GeneratorMeta.fn functionPrototype name 3
  [GeneratorMeta.link (i+1) true]

def parent (i : ObjectId) := StringScripts.proto 0 [(key "constructor",BoxedBrand.link i)]

def allocate (h : World) (name : String) : ObjectId × World :=
  let i := h.nodes.length
  (i,((h.allocate (node name i)).2.allocate (parent i)).2)

def Slots (h : World) (name : String) (i : ObjectId) (t : World) :=
  h.node i = none ∧ t.node i = some (node name i) ∧ t.node (i+1) = some (parent i)

-- The two observed cells alone do not protect unrelated wrappers or
-- the rest of the heap across function instantiation.
def Allocated (h : World) (name : String) (i : ObjectId) (t : World) :=
  allocate h name = (i,t) ∧ Slots h name i t

theorem allocated (h : World) (name : String) :
    Allocated h name (allocate h name).1 (allocate h name).2 := by
  let fn := node name h.nodes.length
  let obj := parent h.nodes.length
  refine ⟨rfl,h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) obj,?_⟩
  change ((h.allocate fn).2.allocate obj).2.node (h.nodes.length+1) = _
  have size : (h.allocate fn).2.nodes.length = h.nodes.length + 1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rw [← size]
  exact (h.allocate fn).2.node_allocate obj

inductive Replacement where
  | datum (d : Datum)
  | inline (b : Body)
  | named (name : String) (b : Body)
  | hoisted (name : String)
  deriving Lean.ToExpr

def global := (initial.node globalId).getD {}
def declare (name : String) (v : Objects.Value) := TopLevel.globalWrite ⟨global,[]⟩ (key name) v

def writable (name : String) := StringPatternDirect.available initial name

def setup : Replacement → Option World
  | .named name _ => do
    guard (writable name)
    let (i,h) := allocate initial name
    return h.setNode globalId (declare name (.object i)).target
  | .hoisted name => do
    guard (writable name)
    return initial.setNode globalId (declare name .undef).target
  | _ => some initial

inductive Started : Replacement → World → Prop where
  | datum : Started (.datum d) initial
  | inline : Started (.inline b) initial
  | named {h : World} : Allocated initial name i h → global.own (key name) = none →
      global.extensible = true →
      (∀ strict, (declare name (.object i)).read (.script strict) (key name) = some (.object i)) →
      Started (.named name b) (h.setNode globalId (declare name (.object i)).target)
  | hoisted : (∀ strict, (TopLevel.Env.mk global []).declare (.script strict) (key name) .variable =
      some (declare name .undef)) →
      (∀ strict, (declare name .undef).read (.script strict) (key name) = some .undef) →
      Started (.hoisted name) (initial.setNode globalId (declare name .undef).target)

theorem writable_slot (ok : writable name = true) :
    global.own (key name) = none ∧ global.extensible = true := of_decide_eq_true ok

theorem started (ok : setup r = some h) : Started r h := by
  cases r with
  | datum => cases ok; exact .datum
  | inline => cases ok; exact .inline
  | named name b =>
    obtain ⟨_,free,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    obtain ⟨fresh,ext⟩ := writable_slot (GeneratorMeta.guarded free)
    exact .named (allocated initial name) fresh ext
      (fun strict => TopLevel.read_script (env := ⟨global,[]⟩) rfl strict _)
  | hoisted name =>
    obtain ⟨_,free,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    obtain ⟨fresh,ext⟩ := writable_slot (GeneratorMeta.guarded free)
    exact .hoisted (fun strict => TopLevel.declare_script (env := ⟨global,[]⟩) rfl fresh ext strict)
      (fun strict => TopLevel.read_script (env := ⟨global,[]⟩) rfl strict _)

end JsProof.Test262.StringReplacePlain
