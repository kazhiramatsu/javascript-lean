import ObjectRegExpConstruct

/-! ECMA-262 (2025) §22.2.6.13. EscapeRegExpPattern can choose among
equivalent spellings. We quantify over deterministic string renderers
so equality for equal slot contents or type observations do not depend
on any particular spelling choice. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDisplay
open Values (Text)
open RegExpConstructor (sourceKey)

structure Original where
  pattern : Text
  flags : Text
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Render := Original → Text
abbrev Slots := ObjectId → Option Original

def empty : Text := [40,63,58,41]

def source (proto : ObjectId) (slots : Slots) (render : Render) :
    Value → Completion Value
  | .object i =>
    match slots i with
    | some original => .normal (.primitive (.text (render original)))
    | none => if i = proto then .normal (.primitive (.text empty)) else .typeError
  | _ => .typeError

theorem slot (hit : slots i = some original) (render : Render) (proto : ObjectId) :
    source proto slots render (.object i) = .normal (.primitive (.text (render original))) := by
  rw [source,hit]

theorem prototype (miss : slots proto = none) (render : Render) :
    source proto slots render (.object proto) = .normal (.primitive (.text empty)) := by
  rw [source,miss,ite_eq_left rfl]

theorem other (miss : slots i = none) (ne : i ≠ proto) (render : Render) :
    source proto slots render (.object i) = .typeError := by
  rw [source,miss,ite_eq_right ne]

theorem identical (a : slots i = some x) (b : slots j = some x) (render : Render)
    (proto : ObjectId) : source proto slots render (.object i) =
      source proto slots render (.object j) := by rw [slot a,slot b]

def descriptor (fn : ObjectId) := Descriptor.accessor (some fn) none false true

def calls (proto fn : ObjectId) (slots : Slots) (render : Render) (next : Calls S) :
    Calls S := fun id receiver args h =>
  if id = fn then (source proto slots render receiver,h) else next id receiver args h

theorem forwarded (next : Calls S) (h : Heap S) (args : List Value) :
    calls proto fn slots render next fn v args h = (source proto slots render v,h) := by
  rw [calls,ite_eq_left rfl]

variable {S : Type} {h : Heap S}

theorem inherited (origin : slots i = some x)
    (found : Search h i sourceKey fuel (some ⟨proto,descriptor fn⟩))
    (render : Render) (next : Calls S) :
    Get (calls proto fn slots render next) h i sourceKey (.object i) fuel
      (.normal (.primitive (.text (render x))),h) := by
  refine ⟨_,found,read_iff.mpr ?_⟩
  change calls proto fn slots render next fn (.object i) [] h = _
  rw [forwarded,slot origin]

theorem prototype_read (absent : slots proto = none)
    (found : Search h proto sourceKey fuel (some ⟨proto,descriptor fn⟩))
    (render : Render) (next : Calls S) :
    Get (calls proto fn slots render next) h proto sourceKey (.object proto) fuel
      (.normal (.primitive (.text empty)),h) := by
  refine ⟨_,found,read_iff.mpr ?_⟩
  change calls proto fn slots render next fn (.object proto) [] h = _
  rw [forwarded,prototype absent]

end JsProof.Objects.RegExpDisplay
