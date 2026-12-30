import Test262StringSplitFaultSetup

/-! The literal call and the borrowed call use the same conversion
rules. Both must end with an object of the declared constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)

open StringSplitOrder (Log)

inductive Form where
  | literal (s : Text) (separator : Entries) (k : Limit)
  | borrowed (receiver separator : Entries)
  deriving Lean.ToExpr

def text (s : Text) := Objects.Value.primitive (.text s)

def run (h : World) : Form → Option (Log × ObjectId)
  | .literal s fs k => do
    let (i,t,ms) ← load fs h []
    let (lim,u,more) ← limit k t ms
    let (.normal f,w) ← StringSplit.lookup u (text s) splitKey | none
    guard (decide (f = splitFn))
    invoke more (text s) i lim w
  | .borrowed rs fs => do
    guard (entry.check h)
    let (r,t,ms) ← load rs h []
    let (u,next) ← probe t r ms
    let (i,w,more) ← load fs u next
    let (lim,v) ← through w
    invoke more (.object r) i lim v

inductive Ran (h : World) : Form → Log → ObjectId → Prop where
  | literal : Loaded fs h [] i t ms → Limited k t ms lim u more →
      StringSplit.Lookup u splitKey splitFn (text s) w →
      Invoked more (text s) i lim w tr e → Ran h (.literal s fs k) tr e
  | borrowed : entry.Read h → Loaded rs h [] r t ms → Probed t r ms u next →
      Loaded fs u next i w more → Through w lim v →
      Invoked more (.object r) i lim v tr e → Ran h (.borrowed rs fs) tr e

theorem ran (ok : run h form = some (tr,e)) : Ran h form tr e := by
  cases form with
  | literal =>
    obtain ⟨⟨_,_,_⟩,sep,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_,_⟩,lim,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next f _ =>
      obtain ⟨_,identity,done⟩ := Assign.bind_some_iff.mp rest
      have eq := of_decide_eq_true (GeneratorMeta.guarded identity)
      subst f
      exact .literal (loaded sep) (limited lim) (StringSplit.looked lookup) (invoked done)
    next => cases rest
  | borrowed =>
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_,_⟩,recv,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_,_⟩,sep,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,sym,done⟩ := Assign.bind_some_iff.mp rest
    exact .borrowed (RegExpMatch.Lookup.read (GeneratorMeta.guarded read)) (loaded recv)
      (probed first) (loaded sep) (through_ok sym) (invoked done)

structure Program where
  constructorName : String
  form : Form
  deriving Lean.ToExpr

def execute (p : Program) := (install p.constructorName).bind fun h => run h p.form
def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ h tr e, Installed p.constructorName h ∧ Ran h p.form tr e ∧ (caught e).Read tr.heap

theorem caught_constructor (ok : Ran h form tr e) : (caught e).Read tr.heap := by
  cases ok with
  | literal _ _ _ stop | borrowed _ _ _ _ _ stop =>
    obtain ⟨_,_,_,read⟩ := stop;exact read

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some out =>
    obtain ⟨tr,e⟩ := out
    obtain ⟨h,setup,done⟩ := Assign.bind_some_iff.mp res
    exact ⟨h,tr,e,installed setup,ran done,caught_constructor (ran done)⟩

end JsProof.Test262.StringSplitFault
