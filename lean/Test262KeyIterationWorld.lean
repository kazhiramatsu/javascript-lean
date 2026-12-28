import Test262FunctionGateRead
import ObjectArrayDefine
import ObjectEnumerateOrdinary
import ObjectForInWalk

/-! A fresh Script realm projection for key snapshots and subsequent
iteration. Every result array shares the same Array.prototype as the
input arrays. Constant getters have identities and can be called on a
later read, but taking an enumerable or all-string snapshot cannot
execute a getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects
open Values (Text Datum)

abbrev V := Objects.Value
structure Context where
  names : List (String × ObjectId) := []
  arrays : List ObjectId := []
  functions : List ObjectId := []
  getters : List (ObjectId × Datum) := []

abbrev World := Heap Context
def root : ObjectId := 0
def arrayProto : ObjectId := 1
def stringProto : ObjectId := 2
def dateProto : ObjectId := 3
def functionProto : ObjectId := 4

def emptyObject : Object := {prototype := some root}

def initial : World :=
  ⟨[{},Arrays.build (some root) 0 [],{prototype := some root,properties := [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false false)]},
    emptyObject,emptyObject],{arrays := [arrayProto]}⟩

def invoke : Calls Context := fun i _ _ h =>
  match h.extra.getters.lookup i with
  | some v => (.normal (.primitive v),h)
  | none => (.typeError,h)

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get invoke h i k (.object i) h.nodes.length | none
  return v

def owns (h : World) (i : ObjectId) (k : Key) : Bool :=
  ((h.node i).bind (·.own k)).isSome

def resolve (h : World) (x : String) := h.extra.names.lookup x

def bindName (h : World) (name : String) (i : ObjectId) :=
  {h with extra := {h.extra with names := (name,i) :: h.extra.names}}

def brand (i : ObjectId) (c : Context) := {c with arrays := i::c.arrays}
def factory : Arrays.Factory Context := ⟨some arrayProto,brand⟩

def ops := Enumerate.ordinary factory invoke (fun _ _ => none)

def safe (name : Text) : Bool :=
  DescriptorScripts.functionKey name && name != Assignments.ascii "prototype" &&
    name != Assignments.ascii "push"

/-- Prototype additions use a disjoint family of fresh names.
No existing intrinsic or array index is writable through this rule. -/
def extraName : Text → Bool
  | 112::114::111::116::111::c::_ => decide (65 ≤ c ∧ c ≤ 90)
  | _ => false

theorem invoke_preserves (i : ObjectId) (self : V) (args : List V) (h : World) :
    (invoke i self args h).2 = h := by
  unfold invoke; cases h.extra.getters.lookup i <;> rfl

theorem immutable {h : World} {k : Key} {i : ObjectId} {out}
    (yes : Objects.Get invoke h i k (.object i) h.nodes.length out) : out.2 = h := by
  obtain ⟨_,_,done⟩ := yes
  generalize Option.map Objects.Found.descriptor _ = d at done
  cases done with
  | getter => exact invoke_preserves _ _ _ _
  | _ => rfl

theorem read_iff {h : World} {k : Key} {i : ObjectId} {v : V} :
    read h i k = some v ↔ Objects.Get invoke h i k (.object i) h.nodes.length (.normal v,h) := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    have evidence := Objects.get_iff.mpr hit
    have same : t = h := immutable evidence
    subst t
    cases r <;> cases done
    exact evidence
  · intro hit
    rw [read,Objects.get_iff.mp hit]
    rfl

theorem distinct_prototypes : arrayProto ≠ stringProto := by decide

end JsProof.Test262.KeyIteration
