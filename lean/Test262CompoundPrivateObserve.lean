import Test262CompoundPrivateExecution

/-!
Read back a stored private field, the sentinel setter flag or the
same method object via a second public method. Public lookup obtains
the closure owner anew and is checked against its receiver's class.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

def auxiliary (h : HeapState) (a : Address) (method label : String) :
    Option (Outcome Memory V) := do
  let id ← Classes.publicMethod h a.receiver method
  let code ← Classes.lookup id h.extra.functions
  guard (decide (code.owner = a.owner ∧ code.body = { result := .read .self label }))
  read h ⟨a.receiver,code.owner,label⟩

def savedField (h : HeapState) (a : Address) : Member → Option (Outcome Memory V)
  | .data _ => auxiliary h a "fieldValue" "field"
  | .capture _ => auxiliary h a "setterCalledWithValue" "setterCalledWith"
  | _ => none

def publicFlag (h : HeapState) (a : Address) :=
  Objects.get inert h a.receiver (key "setterWasCalled") (.object a.receiver) h.nodes.length

def Program.verify (a : Address) (out : Outcome Memory V) (p : Program) : Option HeapState := do
  match p.expect,out with
  | .throws,(.typeError,h) => return h
  | .value d,(.normal v,h) =>
    guard (decide (v = .primitive d))
    return h
  | .stored d expected,(.normal v,h) =>
    guard (decide (v = .primitive d))
    let (.normal got,t) ← savedField h a p.member | none
    guard (decide (got = .primitive expected))
    return t
  | .noSetter d,(.normal v,h) =>
    guard (decide (v = .primitive d))
    let (.normal got,t) ← publicFlag h a | none
    guard (!Objects.Properties.truthy got)
    return t
  | .identity,(.normal v,h) =>
    let (.normal got,t) ← auxiliary h a "getPrivateMethodFunctionObject" "privateMethod" | none
    guard (decide (v = got))
    return t
  | _,_ => none

def Program.run (p : Program) : Option HeapState := do
  let (a,h) ← p.make
  let out ← p.evaluate a h
  p.verify a out

def Program.check (p : Program) := p.run.isSome

variable {p : Program} {a : Address} {h t : HeapState} {d expected old : Datum}
  {out : Outcome Memory V}

theorem observed_field (form : p.expect = .stored d expected)
    (ok : p.verify a out = some t) :
    ∃ h, out = (.normal (.primitive d),h) ∧
      savedField h a p.member = some (.normal (.primitive expected),t) := by
  unfold Program.verify at ok
  rw [form] at ok
  obtain ⟨c,h⟩ := out
  cases c with
  | typeError | throwValue => cases ok
  | normal v =>
    obtain ⟨_,same,next⟩ := unpack ok
    obtain ⟨⟨status,u⟩,read,next⟩ := unpack next
    cases status with
    | typeError | throwValue => cases next
    | normal got =>
      obtain ⟨_,saved,done⟩ := unpack next
      cases done
      rw [of_decide_eq_true (guarded saved)] at read
      rw [of_decide_eq_true (guarded same)]
      exact ⟨_,rfl,read⟩

theorem observed_identity (form : p.expect = .identity)
    (ok : p.verify a out = some t) :
    ∃ h v, out = (.normal v,h) ∧
      auxiliary h a "getPrivateMethodFunctionObject" "privateMethod" = some (.normal v,t) := by
  unfold Program.verify at ok
  rw [form] at ok
  obtain ⟨c,h⟩ := out
  cases c with
  | typeError | throwValue => cases ok
  | normal v =>
    obtain ⟨⟨status,u⟩,read,next⟩ := unpack ok
    cases status with
    | typeError | throwValue => cases next
    | normal got =>
      obtain ⟨_,same,done⟩ := unpack next
      cases done
      rw [of_decide_eq_true (guarded same)]
      exact ⟨_,_,rfl,read⟩

def backing (a : Address) : Address := ⟨a.receiver,a.owner,"setterCalledWith"⟩

def captureBody : Classes.Body :=
  {effect := some (.write .self "setterCalledWith" .parameter)}

theorem capture_write {g s : ObjectId} {start : Datum}
    (slots : Classes.findSlot h a = some (.accessor g s))
    (code : Classes.lookup s h.extra.functions = some ⟨a.owner,captureBody⟩)
    (field : Classes.findSlot h (backing a) = some (.field start)) :
    write (.capture old) h a (.primitive d) =
      some (.normal (),Classes.putSlot h (backing a) (.field d)) := by
  have called : applyCode s a.receiver d h =
      some (.normal .undef,Classes.putSlot h (backing a) (.field d)) := by
    rw [applyCode,Classes.applyCode]
    dsimp only
    rw [code]
    have set : Classes.privateWrite (Classes.applyCode 3) h (backing a) d =
        some (.normal d,Classes.putSlot h (backing a) (.field d)) := by
      rw [Classes.privateWrite,field]
    change (do
      let o ← Classes.privateWrite (Classes.applyCode 3) h (backing a) d
      o.bind (fun _ t => some (.normal Datum.undef,t))) = _
    rw [set]; rfl
  rw [write,Classes.privateWrite,slots]
  dsimp only [setter]
  rw [called]; rfl
end JsProof.Test262.CompoundPrivate
