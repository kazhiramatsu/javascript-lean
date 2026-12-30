import Test262ShadowGateHooks

/-!
One specifier survives all three calls. ValueOf is used only in
the absence of toString. Both ordinary hooks become inaccessible to
the conversion after installation of @@toPrimitive. The observed
error identity is the object freshly thrown by the selected callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)

def install (h : Store) (job : Job) := (prepare h job).getD h
def invoke (h : Store) (key : KeyKind) (fn : ObjectId) :=
  raised h ⟨key,true⟩ fn specifier (if key = .exotic then [str "string"] else [])

def a := install start ⟨.value,true⟩
def aOut := invoke a .value start.nodes.length

def blockedValue := install (reset aOut.2) ⟨.value,false⟩
def b := install blockedValue ⟨.string,true⟩
def bOut := invoke b .string blockedValue.nodes.length

def cFirst := install (reset bOut.2) ⟨.exotic,true⟩
def c := install cFirst ⟨.string,false⟩
def cOut := invoke c .exotic bOut.2.nodes.length

def Setup (h : Store) (job : Job) (t : Store) :=
  Objects.Set unused (provision h job) spec job.op.key (.object h.nodes.length)
    specifier 1 (.normal true,t)

theorem assignments :
    Setup start ⟨.value,true⟩ a ∧
    Setup (reset aOut.2) ⟨.value,false⟩ blockedValue ∧
    Setup blockedValue ⟨.string,true⟩ b ∧
    Setup (reset bOut.2) ⟨.exotic,true⟩ cFirst ∧
    Setup cFirst ⟨.string,false⟩ c :=
  ⟨setup rfl,setup rfl,setup rfl,setup rfl,setup rfl⟩

def Raised (h : Store) (out : Outcome Meter V) (key : KeyKind) (fn : ObjectId) :=
  let args := if key = .exotic then [str "string"] else []
  let e := h.nodes.length
  let thrown : Objects.Completion Request := .throwValue (.object e)
  h.extra.count = 0 ∧ out.2.extra.count = 1 ∧ out.1 = .throwValue (.object e) ∧
  h.node e = none ∧ out.2.extra.events = ⟨fn,⟨key,true⟩,specifier,args,e⟩ :: h.extra.events ∧
  Translated hooks h specifier (.throwValue (.object e),out.2) ∧
  Checked marked hooks h receiver specifier .undef .importValue false (thrown,out.2)

theorem raised_event {h : Store} (zero : h.extra.count = 0)
    (valid : marked h receiver = true)
    (converted : Strings.toText hooks h specifier =
      some (.throwValue (.object h.nodes.length),(invoke h k fn).2)) :
    Raised h (invoke h k fn) k fn := by
  have e := effects h k fn specifier (if k = .exotic then [str "string"] else [])
  have t : Translated hooks h specifier
      (.throwValue (.object h.nodes.length),(invoke h k fn).2) := Strings.coerce_iff.mp converted
  exact ⟨zero,e.2.2.1.trans (congrArg Nat.succ zero),e.1,e.2.1,e.2.2.2.1,t,.abrupt valid t⟩

theorem phases :
    Raised a aOut .value start.nodes.length ∧
    Raised b bOut .string blockedValue.nodes.length ∧
    Raised c cOut .exotic bOut.2.nodes.length :=
  ⟨raised_event rfl rfl rfl,raised_event rfl rfl rfl,raised_event rfl rfl rfl⟩

theorem visits :
    cOut.2.extra.events =
      [⟨bOut.2.nodes.length,⟨.exotic,true⟩,specifier,[str "string"],c.nodes.length⟩,
       ⟨blockedValue.nodes.length,⟨.string,true⟩,specifier,[],b.nodes.length⟩,
       ⟨start.nodes.length,⟨.value,true⟩,specifier,[],a.nodes.length⟩] := rfl

def Exposure (aWant bWant cWant : Nat) :=
  Setup start ⟨.value,true⟩ a ∧ Raised a aOut .value start.nodes.length ∧
  aOut.2.extra.count = aWant ∧
  Setup (reset aOut.2) ⟨.value,false⟩ blockedValue ∧
  Setup blockedValue ⟨.string,true⟩ b ∧ Raised b bOut .string blockedValue.nodes.length ∧
  bOut.2.extra.count = bWant ∧
  Setup (reset bOut.2) ⟨.exotic,true⟩ cFirst ∧
  Setup cFirst ⟨.string,false⟩ c ∧ Raised c cOut .exotic bOut.2.nodes.length ∧
  cOut.2.extra.count = cWant

theorem exposure_iff : Exposure x y z ↔ x = 1 ∧ y = 1 ∧ z = 1 := by
  obtain ⟨u,v,w,s,t⟩ := assignments
  obtain ⟨i,j,k⟩ := phases
  exact ⟨fun ⟨_,_,e,_,_,_,f,_,_,_,g⟩ => ⟨e.symm.trans i.2.1,f.symm.trans j.2.1,g.symm.trans k.2.1⟩,
    by rintro ⟨rfl,rfl,rfl⟩;exact ⟨u,i,i.2.1,v,w,j,j.2.1,s,t,k,k.2.1⟩⟩

end JsProof.Test262.ShadowGate
