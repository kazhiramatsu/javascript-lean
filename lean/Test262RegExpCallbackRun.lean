import Test262RegExpCallbackSite

/-! A call can abruptly complete, select a formal by its actual
argument index, or construct a new ordinary object. A fresh conversion
method is allocated for each corresponding field evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCallback
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open RegExpProtocol (inspect Expected Observed observed)
open RegExpMatch (fields Fields)

inductive Body where
  | halt
  | constant (value : Datum)
  | formal (index : Nat)
  | create (members : Fields)
  deriving Lean.ToExpr

def action (b : Body) : Action := fun h _ args =>
  match b with
  | .halt => some (StringScripts.raiseError h)
  | .constant d => some (.normal (.primitive d),h)
  | .formal n => some (.normal (RegExpClosures.formal args n),h)
  | .create xs => do
    let (i,t) ← fields h xs
    return (.normal (.object i),t)

theorem created (ok : action (.create xs) h self args = some out) :
    ∃ i u o w, h.allocate (proto 0) = (i,u) ∧ h.node i = none ∧
      StringScripts.fields (proto 0) xs u = some (o,w) ∧
      out = (.normal (.object i),w.setNode i o) := by
  rw [action] at ok
  obtain ⟨⟨i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,o,w,fresh,free,eval,last⟩ := RegExpMatch.object_created made
  cases done
  exact ⟨i,u,o,w,fresh,free,eval,congrArg (fun h => (_,h)) last⟩

theorem position (prior : Library) (fn : ObjectId) {m : RegExpReplace.Material}
    (empty : m.captures = []) (s : Text) (h : World) :
    let lib := (install prior fn (action (.formal 1))).exec
    lib.strings.conversion.call h (.object fn) .undef (RegExpReplace.parameters s m) =
       some (.normal (.primitive (.number (.ofNat m.position))),h) := by
  dsimp only
  rw [(dispatch _ _ _ _ _ _).2,RegExpReplace.parameters,empty]
  dsimp only
  split <;> rfl

structure Program where
  site : Site
  body : Body
  subject : Text
  expected : Expected
  deriving Lean.ToExpr

def run (p : Program) : Option World := do
  let (c,h) ← prepare p.site
  let out ← invoke c (action p.body) h p.subject
  inspect p.expected out

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ c h out t, Prepared p.site c h ∧ Invoked c (action p.body) h p.subject out ∧
    Observed p.expected out t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run p with
  | none => rw [ran] at ok;cases ok
  | some t =>
    obtain ⟨⟨c,h⟩,pre,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨out,hit,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨c,h,out,t,prepared pre,invoked hit,observed done⟩

end JsProof.Test262.RegExpCallback
