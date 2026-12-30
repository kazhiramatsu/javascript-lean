import ObjectRegExpCaptureReset
import Test262RegExpContext
import ObjectGlobalVar

/-! Instantiate the three Script var declarations before any assignment.
Resolve both operand names after allocation and the two initial writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaptureReset
open Objects
open Values (Text Datum Number)
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpExecArguments (read Saw saw)
open RegExpMatch (Resolved resolved resolve Lookup)

structure Program where
  regexp : String
  input : String
  result : String
  source : String
  subject : Text
  entries : List Datum
  index : Nat
  deriving Lean.ToExpr

def declare (p : Program) : Option World := do
  let h ← GlobalVar.introduce globalId RegExpContext.initial (key p.regexp)
  let t ← GlobalVar.introduce globalId h (key p.input)
  GlobalVar.introduce globalId t (key p.result)

def Declared (p : Program) (u : World) :=
  ∃ h t, ∀ strict,
    GlobalVar.Introduced globalId strict RegExpContext.initial (key p.regexp) h ∧
    GlobalVar.Introduced globalId strict h (key p.input) t ∧
    GlobalVar.Introduced globalId strict t (key p.result) u

theorem declared (ok : declare p = some u) : Declared p u := by
  obtain ⟨h,x,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,y,z⟩ := Assign.bind_some_iff.mp rest
  exact ⟨h,t,fun strict => ⟨GlobalVar.introduced x strict,GlobalVar.introduced y strict,
    GlobalVar.introduced z strict⟩⟩

def operands (p : Program) (i : ObjectId) : List Lookup :=
  [⟨globalId,key p.regexp,.object i⟩,⟨globalId,key p.input,.primitive (.text p.subject)⟩]

def setup (p : Program) (rx : RegExpContext.Literal) : Option (ObjectId × World) := do
  let h ← declare p
  let (i,r) := StringFlags.create ⟨h,{}⟩ rx.flags
  let t ← GlobalVar.place globalId r.heap (key p.regexp) (.object i)
  let u ← GlobalVar.place globalId t (key p.input) (.primitive (.text p.subject))
  guard (resolve u (operands p i))
  return (i,u)

def Prepared (p : Program) (rx : RegExpContext.Literal) (i : ObjectId) (u : World) :=
  ∃ h t, Declared p h ∧
    let (j,r) := StringFlags.create ⟨h,{}⟩ rx.flags
    i = j ∧ h.node i = none ∧ r.heap.node i = some StringFlags.literal ∧
      StringFlags.original r.scope i = some rx.flags ∧
      (∀ strict, GlobalVar.Placed globalId getter strict r.heap (key p.regexp) (.object i) t ∧
        GlobalVar.Placed globalId getter strict t (key p.input) (.primitive (.text p.subject)) u) ∧
      Resolved u (operands p i)

theorem prepared (ok : setup p rx = some (i,u)) : Prepared p rx i u := by
  obtain ⟨h,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  have fresh := StringFlags.fresh ⟨h,{}⟩ rx.flags
  exact ⟨h,t,declared start,rfl,fresh.1,fresh.2.1,fresh.2.2.1,
    fun strict => ⟨GlobalVar.placed getter first strict,GlobalVar.placed getter second strict⟩,
    resolved (GeneratorMeta.guarded found)⟩

end JsProof.Test262.RegExpCaptureReset
