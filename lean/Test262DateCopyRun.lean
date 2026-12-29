import Test262DateCopyHooks
import Test262DateUtcRun

/-!
The copied instance has a fresh identity and sees the original internal
time. The two old method overrides remain reachable and are never called
on this path. Their diagnostic text is attached to the script syntax.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateCopy
open Objects Objects.Dates
open DatePrecision (initial Constructed constructed)
open DateUtc (compares Compared compared)
open GeneratorMeta (key)

structure Program where
  input : DateFields.Term
  toStringError : Values.Text
  valueOfError : Values.Text
  expected : DateFields.Term
  deriving Repr, Lean.ToExpr

def Program.test (p : Program) : DateUtc.Row := ⟨[],p.expected,true⟩

def check (p : Program) :=
  (DatePrecision.construct [p.input]).any (compares p.test)

def Methods (w : World S) (i f k : ObjectId) :=
  (∀ ops, Get ops w.heap i (key "toString") (.object i) 1 (.normal (.object f),w.heap)) ∧
  (∀ ops, Get ops w.heap i (key "valueOf") (.object i) 1 (.normal (.object k),w.heap))

theorem methods {w : World S} {i f k e} (held : Patched w i f k e) : Methods w i f k :=
  ⟨fun _ => ⟨_,.own held.node rfl,.data⟩,fun _ => ⟨_,.own held.node rfl,.data⟩⟩

def Verified (p : Program) :=
  ∃ e i f k w j t, Constructed [p.input] e ∧ Installed initial i f k e w ∧
    Patched w i f k e ∧ Methods w i f k ∧ Copied w i e j t ∧
    Patched t i f k e ∧ Methods t i f k ∧ Compared p.test e

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases got : DatePrecision.construct [p.input] with
  | none => rw [got] at ok; cases ok
  | some e =>
    rw [got] at ok
    obtain ⟨built,valid⟩ := constructed got
    obtain ⟨i,f,k,w,installed,old,pre⟩ := install DatePrecision.ready valid
    obtain ⟨j,t,duplicated⟩ := copy (DatePrecision.ready.keep pre) old.node old.preserved valid
    have after := old.keep duplicated.result.extendsOld
    exact ⟨e,i,f,k,w,j,t,built,installed,old,methods old,duplicated,after,methods after,compared ok⟩

end JsProof.Test262.DateCopy
