import Test262UsingThrowSuppression

/-!
The three asserted callbacks share one class and one heap. Each receives fresh resource objects and a fresh assertion capability when awaited. The catch case inspects both wrapper objects and compares the three original errors by identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

def run (p : Program) : Option World := do
  let a := p.async
  match p.checks with
  | .series x y z =>
    let f ← UsingOrder.begin a [.errorClass]
    let c ← f.env.errorClass
    let u ← trial a c (prepare x) f
    let v ← trial a c (prepare y) {f with heap:=u}
    trial a c (prepare z) {f with heap:=v}
  | .chain b x y z =>
    let f ← setup a
    let w ← prepare b f
    inspect w x y z

def Checked (a : Bool) (c : ObjectId) (b : Block) (f : Frame) (h : World) : Prop :=
  ∃ w, Prepared b (allocate a f) w ∧ Observed a c f w h

theorem checked {a c b f h} (ok : trial a c (prepare b) f = some h) :
    Checked a c b f h := by
  obtain ⟨w,made,seen⟩ := observed ok
  exact ⟨w,prepared made,seen⟩

def Executed (p : Program) (h : World) : Prop :=
  let a := p.async
  match p.checks with
  | .series x y z =>
    ∃ f c u v, UsingOrder.Created a [.errorClass] f ∧ f.env.errorClass = some c ∧
      Checked a c x f u ∧ Checked a c y {f with heap:=u} v ∧ Checked a c z {f with heap:=v} h
  | .chain b x y z =>
    ∃ f w, setup a = some f ∧ Prepared b f w ∧ Inspected w x y z h

theorem executed {p h} (ok : run p = some h) : Executed p h := by
  obtain ⟨a,mode⟩ := p
  cases mode with
  | series x y z =>
    obtain ⟨f,made,rest⟩ := unpack ok
    obtain ⟨c,ctor,rest⟩ := unpack rest
    obtain ⟨u,one,rest⟩ := unpack rest
    obtain ⟨v,two,three⟩ := unpack rest
    exact ⟨f,c,u,v,UsingOrder.created made,ctor,checked one,checked two,checked three⟩
  | chain b x y z =>
    obtain ⟨f,made,rest⟩ := unpack ok
    obtain ⟨w,init,seen⟩ := unpack rest
    exact ⟨f,w,made,prepared init,inspected seen⟩

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (p.async = helpers) && (run p).any (UsingOrder.success p.async)

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.async = helpers ∧ ∃ h, Executed p h ∧ UsingOrder.Succeeded p.async h

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some h =>
    rw [r] at check
    exact ⟨same,h,executed r,UsingOrder.succeeded check⟩

end JsProof.Test262.UsingThrow
