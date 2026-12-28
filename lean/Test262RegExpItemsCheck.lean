import Test262RegExpMatches
import ObjectRegExpArrayResult

/-! Only results with a fresh array allocation witness can reach
these assertions. Own descriptor absence and a Get yielding undefined
are distinct observations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpItems
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open RegExpIterator (globalId functionPrototype callId)
open RegExpOperand (arrayCtor)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpExecArguments (read Saw saw)
open PrimitiveHome (key)

def checkId := RegExpProtocol.initial.nodes.length
def objId := checkId + 1
def ownId := checkId + 2

def initial : World :=
  let h := RegExpProtocol.initial
  let add (h : World) i k v := h.setNode i (((h.node i).getD {}).put k (BoxedBrand.link v))
  let t := add (add h globalId (key "Object") objId) arrayCtor (key "isArray") checkId
  let u := add t 0 (key "hasOwnProperty") ownId
  let object := proto functionPrototype [(key "prototype",.data (.object 0) false false false)]
  let f := proto functionPrototype
  (((u.allocate f).2.allocate object).2.allocate f).2

def brandPath : List Lookup :=
  [⟨globalId,key "Array",.object arrayCtor⟩,⟨arrayCtor,key "isArray",.object checkId⟩]

def ownPath : List Lookup :=
  [⟨globalId,key "Object",.object objId⟩,⟨objId,key "prototype",.object 0⟩,
   ⟨0,key "hasOwnProperty",.object ownId⟩,⟨ownId,key "call",.object callId⟩]

theorem installed : Resolved initial brandPath ∧ Resolved initial ownPath :=
  ⟨resolved rfl,resolved rfl⟩

inductive Goal where
  | brand
  | nonNull
  | missing (k : Key)
  | value (k : Key) (expected : Datum)
  deriving Lean.ToExpr

def inspect (h : World) (i : ObjectId) : Goal → Bool
  | .brand => resolve h brandPath
  | .nonNull => true
  | .missing k => resolve h ownPath &&
      match h.node i with | some o => (o.own k).isNone | none => false
  | .value k d => read h i k d

def Observed (h : World) (i : ObjectId) : Goal → Prop
  | .brand => Resolved h brandPath ∧ RegExpArrayResult.Classified 1 i h
  | .nonNull => Objects.Value.object i ≠ .primitive .null
  | .missing k => Resolved h ownPath ∧ ∃ o, h.node i = some o ∧ o.own k = none
  | .value k d => Saw h i k d

theorem observed (valid : RegExpArrayResult.Classified 1 i h) (ok : inspect h i g = true) :
    Observed h i g := by
  cases g with
  | brand => exact ⟨resolved ok,valid⟩
  | nonNull => intro eq;cases eq
  | value => exact saw ok
  | missing k =>
    obtain ⟨method,empty⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨resolved method,?_⟩
    split at empty
    next o eq =>
      refine ⟨o,eq,?_⟩
      cases lookup : o.own k with
      | none => rfl
      | some => rw [lookup] at empty;cases empty
    next => cases empty

theorem every {goals : List Goal} (valid : RegExpArrayResult.Classified 1 i h)
    (ok : goals.all (inspect h i) = true) : ∀ g ∈ goals, Observed h i g := by
  induction goals with
  | nil => intro _ mem;cases mem
  | cons g rest ih =>
    obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp ok
    intro a mem
    cases mem with
    | head => exact observed valid first
    | tail _ hit => exact ih others a hit

end JsProof.Test262.RegExpItems
