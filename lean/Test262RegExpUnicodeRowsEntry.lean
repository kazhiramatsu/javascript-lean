import Test262RegExpCodePoint
import Test262RegExpUnicodeExec

/-! Compile Unicode syntax independently of the supplied subject or
outcome. The fragment has no capture groups. A successful compareArray
checks the actual match array's length and first element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpUnicodeRows
open Objects
open Values (Text)
open RegExpCursor (Context create)
open RegExpUnicodeExec (invoke invoked Invoked Result inspect Observed)
open StringScripts (World)

structure Query where
  subject : Text
  expected : Option Text
  deriving Lean.ToExpr

structure Group where
  source : Text
  queries : List Query
  deriving Lean.ToExpr

def compile (pattern : Text) : Option RegExpCore.Code := do
  let .full code ← RegExpCodePoint.compile pattern [117] | none
  return code

structure Compiled (pattern : Text) (code : RegExpCore.Code) : Prop where
  parsed : RegExpCodePoint.compile pattern [117] = some (.full code)
  valid : Text.Valid pattern
  matcher : ∃ p, RegExpCodePoint.Terms false pattern .empty p ∧
    code = ⟨p,0,false,false,false⟩

theorem compiled (ok : compile pattern = some code) : Compiled pattern code := by
  obtain ⟨rule,form,rest⟩ := Assign.bind_some_iff.mp ok
  cases rule with
  | folding => cases rest
  | full p =>
    cases rest
    obtain ⟨fs,flags,_,_,valid,_,_,expr,terms,q⟩ := RegExpCodePoint.full form
    have eq : fs = ['u'] := by
      cases fs with
      | nil => cases flags
      | cons c fs =>
        rw [List.map_cons] at flags
        obtain ⟨t,tail⟩ := List.cons.inj flags
        have one : c = 'u' := by rw [← Char.toNat_inj,t]; rfl
        subst c
        cases fs with
        | nil => rfl
        | cons => cases tail
    subst fs
    exact ⟨form,valid,expr,terms,q⟩

def goals : Option Text → List RegExpUnicodeExec.Goal
  | none => [.miss]
  | some s =>
      [.array (.value Assign.lengthKey (.number (.ofNat 1))),
       .array (.value (Assign.indexKey 0) (.text s))]

def step (c : Context) (h : World) (q : Query) : Option World := do
  let (out,t) ← invoke .ecma2025 c h q.subject
  guard ((goals q.expected).all (inspect c.id t out))
  return t

def Checked (c : Context) (h : World) (q : Query) (t : World) :=
  ∃ out, Invoked .ecma2025 c h q.subject (out,t) ∧
    RegExpUnicode.exec RegExpSteps.ops c.slots h (.object c.id) (RegExpUnicodeExec.primitive q.subject) =
      some (out,t) ∧
    ∀ g ∈ goals q.expected, Observed c.id t out g

theorem checked (ok : step c h q = some t) : Checked c h q t := by
  obtain ⟨⟨out,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,good,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  have ran := invoked hit
  refine ⟨out,ran,?_,RegExpUnicodeExec.every (RegExpUnicodeExec.allocation ran.2)
    (GeneratorMeta.guarded good)⟩
  rw [← RegExpUnicodeExec.ordinary]
  exact RegExpUnicodeExec.call_iff.mpr ran.2

end JsProof.Test262.RegExpUnicodeRows
