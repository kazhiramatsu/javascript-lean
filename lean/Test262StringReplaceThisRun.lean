import Test262StringReplaceThisCall

/-! Method lookup precedes both arguments. Require a normally
completed replace call and one successful callback trace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (initial)

open RegExpProtocol (Instance)
open StringPatternReplace (invoke Invoked locate Located)

structure Program where
  name : String
  result : Option Result
  subject : Text
  pat : RegExpSyntax.Literal
  body : Body
  deriving Lean.ToExpr

def library (p : Program) (r : Instance) (i : ObjectId) :=
  extend (StringPattern.matchesOps r) i p.name p.body

def execute (p : Program) : Option World := do
  guard (StringPattern.charRange p.subject && p.subject.length ≤ 192)
  let h ← setup p.name p.result
  let t ← locate p.subject h
  let (r,u) := StringPattern.create p.pat t
  let (i,v) := allocate u
  let (out,w) ← invoke (library p r i) r v p.subject (.object i)
  guard (decide (w.extra.ticks = [marker p.body]))
  store w out p.result

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ h t r u i v out w z,
    Prepared p.name p.result h ∧ Located p.subject h t ∧ StringPattern.Created p.pat t r u ∧
    Allocated u i v ∧ RegExpReplace.callable (library p r i) v (.object i) = true ∧
    (∀ (h' : World) self args result, h'.node i = some (functionNode i) →
      (library p r i).exec.strings.conversion.call h' (.object i) self args = some result →
      Applied p.name p.body h' self result) ∧
    Invoked (library p r i) r v p.subject (.object i) out w ∧
    w.extra.ticks = [marker p.body] ∧ Observed w out p.result z

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some z =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp res
    obtain ⟨h,init,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,got,rest⟩ := Assign.bind_some_iff.mp rest
    let r := (StringPattern.create p.pat t).1
    let u := (StringPattern.create p.pat t).2
    let i := (allocate u).1
    let v := (allocate u).2
    obtain ⟨⟨out,w⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ticks,obs⟩ := Assign.bind_some_iff.mp rest
    refine ⟨h,t,r,u,i,v,out,w,z,prepared init,StringPatternReplace.located got,
      StringPattern.created p.pat t,allocated u,callable _ _ _ (allocated u).2.1,?_,
      StringPatternReplace.invoked called,of_decide_eq_true (GeneratorMeta.guarded ticks),
      observed obs⟩
    intro h' self args result present call
    unfold library at call
    rw [entered _ _ _ present] at call
    exact applied call

end JsProof.Test262.StringReplaceThis
