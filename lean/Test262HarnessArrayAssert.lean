import Test262HarnessArrayFormat

/-!
The first primitive argument short-circuits the test. When both
receivers are present, a mismatch triggers a second pass to format the
whole pair, even if the comparison stopped at the first index.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Input where
  | missing | nil | ref (r : Receiver)
  deriving DecidableEq

inductive Message where
  | ordinary (text : Text)
  | symbol (description : Text)
  | unused
  deriving Lean.ToExpr

/-- A symbol message is converted even on success. For the other
non-string literals accepted by the reader only success is supported. -/
def diagnostic : Message → Option Text
  | .ordinary text => some text
  | .symbol name => some (symbolName (some name))
  | .unused => none

inductive Decision where
  | pass
  | fail (message : Text)
  deriving DecidableEq

def primitiveMessage (actual : Bool) (x message : Text) : Text :=
  ascii (if actual then "Actual" else "Expected") ++ ascii " argument [" ++ x ++
  ascii "] shouldn't be primitive. " ++ message

def mismatchMessage (x y message : Text) : Text :=
  ascii "Actual " ++ x ++ ascii " and expected " ++ y ++
  ascii " should have the same contents. " ++ message

def rejectPrimitive (actual : Bool) (text : Text) (msg : Option Text) : Option Decision := do
  return .fail (primitiveMessage actual text (← msg))

def objects (names : Registry) (h : World) (a b : Receiver) (msg : Option Text) :
    Option Decision := do
  let same ← check h a b
  if same then return .pass
  let left ← format names h a
  let right ← format names h b
  return .fail (mismatchMessage left right (← msg))

def judge (names : Registry) (h : World) (msg : Option Text) : Input → Input → Option Decision
  | .missing,_ => rejectPrimitive true (ascii "undefined") msg
  | .nil,_ => rejectPrimitive true (ascii "null") msg
  | .ref _,.missing => rejectPrimitive false (ascii "undefined") msg
  | .ref _,.nil => rejectPrimitive false (ascii "null") msg
  | .ref a,.ref b => objects names h a b msg

theorem passed {names h msg x y} (ok : judge names h msg x y = some .pass) :
    ∃ a b, x = .ref a ∧ y = .ref b ∧ a.count = b.count ∧
      (∀ i, i < a.count → sameAt h a b i) ∧ Compared h a b true := by
  have no {actual text} : rejectPrimitive actual text msg ≠ some .pass := by
    cases msg <;> intro eq <;> cases eq
  cases x with
  | missing | nil => exact False.elim (no ok)
  | ref a =>
    cases y with
    | missing | nil => exact False.elim (no ok)
    | ref b =>
      rw [judge,objects] at ok
      obtain ⟨result,hit,rest⟩ := unpack ok
      cases result with
      | true => exact ⟨a,b,rfl,rfl,(covers hit).1,(covers hit).2,compared hit⟩
      | false =>
        obtain ⟨_,_,next⟩ := unpack rest
        obtain ⟨_,_,tail⟩ := unpack next
        obtain ⟨_,_,final⟩ := unpack tail
        cases final

theorem failure {names h msg a b message}
    (ok : judge names h msg (.ref a) (.ref b) = some (.fail message)) :
    Compared h a b false ∧
    ∃ left right suffix, format names h a = some left ∧ format names h b = some right ∧
      msg = some suffix ∧ message = mismatchMessage left right suffix := by
  rw [judge,objects] at ok
  obtain ⟨result,hit,rest⟩ := unpack ok
  cases result with
  | true => cases rest
  | false =>
    obtain ⟨left,l,next⟩ := unpack rest
    obtain ⟨right,r,tail⟩ := unpack next
    obtain ⟨suffix,hmsg,eq⟩ := unpack tail
    cases eq
    exact ⟨compared hit,left,right,suffix,l,r,hmsg,rfl⟩

def emit : Decision → TryCatch.Action
  | .pass => HarnessSelf.normal
  | .fail t => HarnessSelf.failWith t

theorem omitted_first (h : World) (ys : Input) :
    judge [] h (some []) .missing ys = some (.fail
      (ascii "Actual argument [undefined] shouldn't be primitive. ")) := by rfl

end JsProof.Test262.HarnessArray
