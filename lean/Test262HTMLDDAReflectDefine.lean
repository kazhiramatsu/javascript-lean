import Test262HTMLDDAReflectBase

/-! Literal descriptor conversion and dependent writes. The descriptor
slot can be reused after a call when the attribute object never escapes.
The proxy path allocates a distinct trap argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V key)
open Properties (Fields toDescriptor applyOne Applies applyOne_iff)
open ProxyCall (includeField descriptorObject)

def named (fn : Option ObjectId) : V := match fn with
  | none => .undef
  | some i => .object i

def literal (d : Fields) : Object :=
  let o := includeField (descriptorObject d) "get" (d.getter.map named)
  includeField o "set" (d.setter.map named)

def valueField (v : V) : Fields := {value := some v}
def getField (i : ObjectId) : Fields := {getter := some (some i)}
def setField (i : ObjectId) : Fields := {setter := some (some i)}

abbrev Edit := Key × Fields
def scratch (h : World) (d : Fields) := h.setNode attrs (literal d)
def convert (h : World) := toDescriptor hooks h h.nodes.length (.object attrs)
def Converted (h t : World) (d : Fields) :=
  Properties.Converts hooks attrs h.nodes.length h {} Properties.order (.normal d,t)

theorem converts {h t : World} {d} (ok : convert h = some (.normal d,t)) :
    Converted h t d := Properties.convert_iff.mp ok

def write (h : World) (e : Edit) : Option (Reply × World) := do
  let (.normal d,v) ← convert (scratch h e.2) | none
  let (.normal value,t) ← applyOne .reflect v target e.1 d | none
  return (.scalar value,t)

def Written (h : World) (e : Edit) (r : Reply) (t : World) :=
  ∃ d v value, Converted (scratch h e.2) v d ∧
    Applies .reflect v target e.1 d (.normal value,t) ∧ r = .scalar value

theorem write_sound {h e r t} (ok : write h e = some (r,t)) : Written h e r t := by
  unfold write at ok
  obtain ⟨⟨out,a⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases out with
  | normal d =>
    obtain ⟨⟨out,b⟩,ran,finished⟩ := Assign.bind_some_iff.mp rest
    cases out with
    | normal value =>
      cases finished
      exact ⟨d,a,value,converts got,applyOne_iff.mp ran,rfl⟩
    | _ => cases finished
  | _ => cases rest

def edits (h : World) : List Edit → Option (Replies × World)
  | [] => some ([],h)
  | e::es => do
    let (r,u) ← write h e
    let (rs,t) ← edits u es
    return (r::rs,t)

inductive History : World → List Edit → Replies → World → Prop where
  | stop : History h [] [] h
  | more : Written h e r u → History u es rs t → History h (e::es) (r::rs) t

theorem history {h es rs t} (ok : edits h es = some (rs,t)) : History h es rs t := by
  induction es generalizing h rs with
  | nil => cases ok; exact .stop
  | cons e es ih =>
    rw [edits] at ok
    obtain ⟨⟨r,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tail,a⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .more (write_sound hit) (ih ran)

def reports (h : World) (es : List Edit) := (edits h es).map Prod.fst

theorem reports_sound {h es rs} (ok : reports h es = some rs) :
    ∃ t, History h es rs t := by
  unfold reports at ok
  cases hit : edits h es with
  | none => rw [hit] at ok; cases ok
  | some a =>
    cases a with
    | mk xs t =>
      rw [hit] at ok
      cases ok
      exact ⟨t,history hit⟩

end JsProof.Test262.HTMLDDAReflect
