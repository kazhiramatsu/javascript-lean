import ObjectIntlRelativeSteps
import ObjectArrayDenseTrace

/-!
ECMA-402 §18.5.3–5. Locale data is an arbitrary implementation of
the remaining partition operation for one initialized receiver. It may
even distinguish positive and negative zero. Every returned part has
ordinary data properties. The unit property is absent for literal text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Relative
open Values (Text)

structure Part where
  kind : Text
  value : Text
  unit : Option Text
  deriving Repr, DecidableEq

inductive Chunk where
  | literal (value : Text)
  | number

def expand (unit : Text) (digits : List (Text × Text)) : Chunk → List Part
  | .literal v => [⟨[108,105,116,101,114,97,108],v,none⟩]
  | .number => digits.map fun pair => ⟨pair.1,pair.2,some unit⟩

def makeParts (unit : Text) (pattern : List Chunk) (digits : List (Text × Text)) :=
  pattern.flatMap (expand unit digits)

abbrev Data := Arguments → List Part

def format (data : Data) (args : Arguments) : Text := (data args).flatMap Part.value

def typeKey := Key.string [116,121,112,101]
def valueKey := Key.string [118,97,108,117,101]
def unitKey := Key.string [117,110,105,116]
def text (s : Text) := Value.primitive (.text s)
def optional : Option Text → Value
  | some word => text word
  | none => .undef

def Part.view (part : Part) : Object :=
  let o := (({prototype:=some 0} : Object).put typeKey (.fresh (text part.kind))).put
    valueKey (.fresh (text part.value))
  match part.unit with
  | none => o
  | some unit => o.put unitKey (.fresh (text unit))

abbrev Memory := Heap Unit

structure Fields (call : Calls Unit) (h : Memory) (v : Value) (p : Part) : Prop where
  read : ∃ id, v = .object id ∧
    Get call h id typeKey v 2 (.normal (text p.kind),h) ∧
    Get call h id valueKey v 2 (.normal (text p.value),h) ∧
    Get call h id unitKey v 2 (.normal (optional p.unit),h)

theorem Part.fields {id : ObjectId} {h : Memory} {p : Part}
    (parent : h.node 0 = some {}) (node : h.node id = some p.view)
    (call : Calls Unit) : Fields call h (.object id) p := by
  obtain ⟨k,v,u⟩ := p
  refine ⟨⟨id,rfl,⟨some ⟨id,.fresh (text k)⟩,.own node ?_,.data⟩,
    ⟨some ⟨id,.fresh (text v)⟩,.own node ?_,.data⟩,?_⟩⟩
  · cases u <;> rfl
  · cases u <;> rfl
  · cases u with
    | none => exact ⟨none,.parent node rfl rfl (.missing parent rfl rfl),.absent⟩
    | some word => exact ⟨some ⟨id,.fresh (text word)⟩,.own node rfl,.data⟩

/-- Only the first 2^32−1 properties are array indices. Subsequent
    decimal properties do not increase length or overwrite these
    indices, and are unobserved by the length-bounded loop. -/
def indexed : Nat → List Part → List Part
  | 0,_ | _,[] => []
  | n+1,p::ps => p::indexed n ps

theorem bounded (n : Nat) (ps : List Part) : (indexed n ps).length ≤ n := by
  induction n generalizing ps with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases ps with
    | nil => exact Nat.zero_le _
    | cons _ ps => exact Nat.succ_le_succ (ih ps)

theorem unchanged {ps : List Part} {n} (small : ps.length ≤ n) : indexed n ps = ps := by
  induction ps generalizing n with
  | nil => cases n <;> rfl
  | cons _ ps ih =>
    cases n with
    | zero => cases small
    | succ n => rw [indexed,ih (Nat.le_of_succ_le_succ small)]

end JsProof.Objects.Intl.Relative
