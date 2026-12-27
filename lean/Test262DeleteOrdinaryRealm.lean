import Test262DeleteOrdinaryRead

/-!
Install only the observable Script globals and their descriptors.
Declarations are instantiated before evaluation. Object, array and
function identities are allocated in the same heap as the global.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

def immutable (v : V) : Descriptor := .data v false false false
def replaceable (v : V) : Descriptor := .data v true false true

def initial : Option World := do
  let h := AssignmentVariable.initial
  let (fn,h) := h.allocate (ObjectBox.functionObject 3)
  let (json,h) := h.allocate {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "stringify",replaceable (.object fn))]}
  let (math,h) := h.allocate {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "E",immutable (.primitive (.number Constants.Positive.e.value))),
      (key "LN2",immutable (.primitive (.number Constants.Positive.ln2.value)))]}
  let current ← h.node global
  let obj := (current.put (key "JSON") (replaceable (.object json))).put
    (key "Math") (replaceable (.object math))
  return h.setNode global (obj.put (key "NaN") (immutable (.primitive (.number .nan))))

def Setup.names : Setup → List String
  | .array .. => ["a"]
  | .descriptor true .. => ["o","getter","desc"]
  | .descriptor false .. => ["o","desc"]
  | .empty | .withObject _ => ["o"]
  | .globalObject => ["global"]
  | .named _ => ["x"]
  | .func => ["foo"]
  | .plain => []

def Program.declarations (p : Program) : List AssignmentVariable.Command :=
  let later := match p.placement with
    | .direct _ | .throws _ => []
    | _ => ["d"]
  (p.setup.names ++ later).map fun x => .declare x none

def setVar (strict : Bool) (h : World) (name : String) (v : V) : Option World := do
  let (.normal result,t) ← AssignmentVariable.Target.assign strict (constant v) (.binding name) h | none
  guard (decide (result = v))
  return t

def extra (strict : Bool) (h : World) (name : String) (v : V) : Option World := do
  let (.normal result,t) ← AssignmentVariable.Target.assign strict (constant v)
    (.member name (str "x")) h | none
  guard (decide (result = v))
  return t

def descriptor (strict : Bool) (h : World) (getter : Bool) (v : V) (config : Bool) :
    Option World := do
  let (field,value,t) ← if getter then do
      let (fn,t) := ObjectBox.generated h v
      pure ("get",fn,← setVar strict t "getter" fn)
    else pure ("value",v,h)
  let (desc,t) := ObjectBox.literalObject t [(key field,value),(key "configurable",flag config)]
  let t ← setVar strict t "desc" desc
  let (.normal (.object id),t) ← AssignmentVariable.read strict "o" t | none
  let (.normal obj,u) ← Objects.Properties.defineProperty .object CompoundWrite.descriptorHooks
    t t.nodes.length (.object id) (key "foo") desc | none
  guard (decide (obj = .object id))
  return u

def Setup.run (strict : Bool) (h : World) : Setup → Option World
  | .plain => some h
  | .globalObject => setVar strict h "global" (.object global)
  | .named v => setVar strict h "x" v
  | .func =>
    let (fn,t) := ObjectBox.generated h .undef
    setVar strict t "foo" fn
  | .array items v => do
    let (a,t) ← ObjectBox.literalArray h items
    extra strict (← setVar strict t "a" a) "a" v
  | .empty =>
    let (obj,t) := ObjectBox.literalObject h []
    setVar strict t "o" obj
  | .withObject v => do
    let (obj,t) := ObjectBox.literalObject h []
    extra strict (← setVar strict t "o" obj) "o" v
  | .descriptor getter v config => do
    let (obj,t) := ObjectBox.literalObject h []
    DeleteOrdinary.descriptor strict (← setVar strict t "o" obj) getter v config

def Program.setupHeap (strict : Bool) (p : Program) : Option World := do
  let h ← initial
  p.setup.run strict (← AssignmentVariable.prepare h p.declarations)

variable {strict : Bool} {h t : World} {name : String} {v : V} {p : Program}

theorem setVar_iff :
    setVar strict h name v = some t ↔
      ∃ u, AssignmentVariable.Link strict (.binding name) h u u v t := by
  unfold setVar
  constructor
  · intro ok
    obtain ⟨⟨exit,_⟩,ran,ok⟩ := unpack ok
    cases exit <;> try cases ok
    obtain ⟨_,_,done⟩ := unpack ok
    cases done
    obtain ⟨_,_,link,rhs⟩ := AssignmentVariable.link_iff.mp ran
    cases rhs
    exact ⟨_,link⟩
  · rintro ⟨_,link⟩
    exact repack (AssignmentVariable.link_iff.mpr ⟨_,_,link,rfl⟩) (repack (require_eq rfl) rfl)

def Prepared (strict : Bool) (p : Program) (h : World) : Prop :=
  ∃ s t, initial = some s ∧ AssignmentVariable.Instantiates s p.declarations t ∧
    p.setup.run strict t = some h

theorem setup_iff : p.setupHeap strict = some h ↔ Prepared strict p h := by
  unfold Program.setupHeap
  constructor
  · intro ok
    obtain ⟨_,created,ok⟩ := unpack ok
    obtain ⟨_,bound,ready⟩ := unpack ok
    exact ⟨_,_,created,AssignmentVariable.prepare_iff.mp bound,ready⟩
  · rintro ⟨_,_,created,bound,ready⟩
    exact repack created (repack (AssignmentVariable.prepare_iff.mpr bound) ready)
end JsProof.Test262.DeleteOrdinary
