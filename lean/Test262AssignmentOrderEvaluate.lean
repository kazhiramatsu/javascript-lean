import Test262AssignmentOrderBinding
import Test262AssignmentOrderCursor

/-!
Destructuring produces a source object and a target Reference. The
source key is converted before target evaluation. The target key stays
raw until PutValue, after the source read or step and any default.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

inductive Input where
  | keyed (obj : ObjectId) (field : Key) (getter : Text) (nameLookup : Option Text)
  | iter (cursor : Iterator) (record : Record)

def keyed (h : World) (src raw : V) (code : Property) (env : Option Text) :
    Option (Input × World) := do
  let .object obj := src | none
  let (.normal k,t) ← convert "sourceKey" code.coerce h raw | none
  guard (decide (k = key "p"))
  return (.keyed obj k code.getter env,t)

def prepare (h : World) : Kind → Option (Input × World)
  | .iterator code cursor => do
    let (src,t) ← cursorSource (← push h code.source)
    let (record,u) ← acquire cursor t src
    return (.iter cursor record,u)
  | .property code argument input => do
    let (src,t) ← source (← push h code.source)
    let (raw,t) := propKey (← push t argument) "sourceKey" "p"
    keyed t src raw input none
  | .bound input title fallback => do
    let t ← boundRealm h fallback
    let (.normal src,t) ← resolve title "source" t | none
    let (.normal raw,t) ← resolve title "sourceKey" t | none
    keyed t src raw input (some title)

def base : Kind → Expression State
  | .iterator code _ | .property code .. => fun h => do
    let (obj,t) ← target (← push h code.target)
    return (.normal obj,t)
  | .bound _ title _ => resolve title "target"

def index : Kind → Expression State
  | .iterator code _ | .property code .. => fun h => do
    let (obj,t) := propKey (← push h code.argument) "targetKey" "q"
    return (.normal obj,t)
  | .bound _ title _ => resolve title "targetKey"

def give (h : World) : Option Text → Option (Outcome State V)
  | none => some (.normal .undef,h)
  | some title => resolve title "defaultValue" h

def Input.read : Input → Expression State
  | .iter cursor record => step cursor record
  | .keyed obj k getter env => fun h => do
    let (.normal value,t) ← Objects.get (calls "source" ".get" getter 0) h obj k (.object obj)
      h.nodes.length | none
    guard (decide (value = .undef))
    give t env

def Input.Read (h : World) (value : V) (t : World) : Input → Prop
  | .iter cursor record => value = .undef ∧ Exhausted cursor record h t
  | .keyed obj k getter env => ∃ u, Get (calls "source" ".get" getter 0) h obj k (.object obj)
      h.nodes.length (.normal .undef,u) ∧ give u env = some (.normal value,t)

theorem read_iff {input : Input} {h t : World} {v : V} :
    input.read h = some (.normal v,t) ↔ input.Read h v t := by
  cases input with
  | iter => exact step_iff
  | keyed =>
    rw [Input.read,Input.Read]
    constructor
    · intro ok
      obtain ⟨⟨status,_⟩,read,ok⟩ := unpack ok
      cases status <;> try cases ok
      obtain ⟨_,eq,done⟩ := unpack ok
      rw [of_decide_eq_true (guarded eq)] at read
      exact ⟨_,get_iff.mpr read,done⟩
    · rintro ⟨_,read,done⟩
      exact repack (get_iff.mp read) (repack (require_eq rfl) done)

def actions (strict : Bool) (p : Program) (input : Input) :=
  Objects.Assignment.Property.actions (hooks p) strict (base p.kind) (index p.kind) input.read

def execute (strict : Bool) (p : Program) (input : Input) (h : World) : Option World := do
  let (.normal _,t) ← Objects.Assignment.run (actions strict p input) h | none
  return t

def Ordered (strict : Bool) (p : Program) (input : Input) (h z : World) : Prop :=
  ∃ b t k u v w, base p.kind h = some (.normal b,t) ∧ index p.kind t = some (.normal k,u) ∧
    input.Read u v w ∧ Objects.Assignment.Property.Written (hooks p) strict w (b,k) v (.normal (),z)

theorem execute_iff {strict : Bool} {p : Program} {input : Input} {h z : World} :
    execute strict p input h = some z ↔ Ordered strict p input h z := by
  unfold execute
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,run,done⟩ := unpack ok
    cases status <;> try cases done
    obtain ⟨_,_,_,_,_,lhs,arg,read,write⟩ :=
      Objects.Assignment.Property.success.mp (Objects.Assignment.run_iff.mp run)
    exact ⟨_,_,_,_,_,_,lhs,arg,read_iff.mp read,write⟩
  · rintro ⟨_,_,_,_,_,_,lhs,arg,read,write⟩
    have success := Objects.Assignment.Property.success.mpr
      ⟨_,_,_,_,_,lhs,arg,read_iff.mpr read,write⟩
    exact repack (Objects.Assignment.run_iff.mpr success) rfl
end JsProof.Test262.AssignmentOrder
