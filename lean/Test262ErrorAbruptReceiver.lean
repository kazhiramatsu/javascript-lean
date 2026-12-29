import Test262ErrorAbruptSequence
import ObjectStringCreation

/-!
Unbound calls pass undefined to the builtin in both Script modes. The alternate global receiver would throw the test harness error. In the forEach client, explicitly calling String(v) for the template diagnostic succeeds even for Symbol(), before the builtin rejects that primitive receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorAbrupt
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (ops text)
open ErrorFamily (Family)

def declared : Object := ({} : Object).put toStringKey (TopLevel.varProperty .undef)
def insert (o : Object) (k : Key) (g : ObjectId) : Option Object := do
  let d ← Objects.Properties.validate o.extensible (o.own k) {getter:=some (some g)}
  return o.put k d

def first := declared.put nameKey (.accessor (some 20) none false false)
def poisoned := first.put messageKey (.accessor (some 21) none false false)

def setup : Store :=
  let o := ((initial.allocate {}).2.allocate {}).2
  let p := ((o.allocate {}).2.allocate
    (({} : Object).put toStringKey (.data (.object 19) true false true))).2
  (p.allocate poisoned).2

def globals := setup.setNode 23 (poisoned.put toStringKey (TopLevel.varProperty (.object 19)))

def traps : Calls Unit := fun fn receiver args h =>
  if fn = 20 then getter 20 23 (ascii "name lookup should not be performed") fn receiver args h
  else getter 21 23 (ascii "message lookup should not be performed") fn receiver args h

def Bare (strict : Bool) :=
  (TopLevel.Goal.script strict).thisValue 23 = .object 23 ∧
  TopLevel.Env.declare ⟨{},[]⟩ (.script strict) toStringKey .variable = some ⟨declared,[]⟩ ∧
  insert declared nameKey 20 = some first ∧ insert first messageKey 21 = some poisoned ∧
  Get traps setup 22 toStringKey (.object 22) 1 (.normal (.object 19),setup) ∧
  Objects.Set traps setup 23 toStringKey (.object 19) (.object 23) 1 (.normal true,globals) ∧
  Get traps globals 23 toStringKey (.object 23) 1 (.normal (.object 19),globals) ∧
  ErrorText.invoke (ops traps) traps globals .undef = some (.typeError,globals)

theorem unbound (strict : Bool) : Bare strict :=
  ⟨rfl,rfl,rfl,rfl,get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem global_would_throw :
    let msg := ascii "name lookup should not be performed"
    ErrorText.invoke (ops traps) traps globals (.object 23) =
      some (.throwValue (.object globals.nodes.length),(globals.allocate (testError msg)).2) :=
  stops_at_name (h:=globals) (i:=23) (g:=20) (e:=false) (c:=false)
    (o:=poisoned.put toStringKey (TopLevel.varProperty (.object 19)))
    (by decide) rfl rfl _ traps (entered 20 23 _ globals)

inductive Primitive where
  | undef | null | one | flag | word | symbol
  deriving Repr, Lean.ToExpr

def Primitive.value : Primitive → V
  | .undef => .undef
  | .null => .primitive .null
  | .one => .primitive (.number (.ofNat 1))
  | .flag => .primitive (.flag true)
  | .word => text (ascii "string")
  | .symbol => .symbol 2

def Primitive.shown : Primitive → Text
  | .undef => ascii "undefined"
  | .null => ascii "null"
  | .one => ascii "1"
  | .flag => ascii "true"
  | .word => ascii "string"
  | .symbol => ascii "Symbol()"

def diagnosticOps : Strings.Ops Unit :=
  {ops quiet with codec := { (ops quiet).codec with
    number := fun n => if n = .ofNat 1 then some (ascii "1") else none } }

def Primitive.message (p : Primitive) (h : Store) : Option (Outcome Unit Text) := do
  let result ← Strings.Creation.convert diagnosticOps h false (.supplied p.value none)
  return result.map fun v => ascii "Error.prototype.toString.call(" ++ v ++ ascii ")"

def Primitive.Refused (p : Primitive) (h : Store) :=
  Strings.Creation.Converted diagnosticOps h false (.supplied p.value none) (.normal p.shown,h) ∧
  p.message h = some (.normal (ascii "Error.prototype.toString.call(" ++ p.shown ++ ascii ")"),h) ∧
  ∀ call : Calls Unit, ErrorText.invoke (ops call) call h p.value = some (.typeError,h)

theorem primitive (p : Primitive) (h : Store) : p.Refused h := by
  cases p <;> exact ⟨Strings.Creation.convert_iff.mp rfl,rfl,fun _ => rfl⟩

def receivers : List Primitive := [.undef,.null,.one,.flag,.word,.symbol]

theorem each (h : Store) : receivers.length = 6 ∧ ∀ p ∈ receivers, p.Refused h :=
  ⟨rfl,fun p _ => primitive p h⟩

end JsProof.Test262.ErrorAbrupt
