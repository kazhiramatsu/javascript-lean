import Test262EqualityHookEffects

/-!
ECMA-262 16th edition §7.2.13 steps 9 through 12. A Boolean becomes a Number before conversion of the object operand. Numeric text and symbol identity follow the shared primitive comparison. A throw skips the final comparison and retains the heap after the hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

inductive Atom where
  | number (n : Nat)
  | text (s : Text)
  | symbol
  | boolean (b : Bool)
  deriving Lean.ToExpr

def Atom.value : Atom → V
  | .number n => num n
  | .text s => .primitive (.text s)
  | .symbol => .symbol EqualityHook.symbol
  | .boolean b => flag b

def Atom.normalized (a : Atom) := BinaryScript.flagNumber a.value

theorem before_object (b : Bool) :
    (Atom.boolean b).normalized = num (if b then 1 else 0) := rfl

structure Query where
  objectFirst : Bool
  operand : Atom
  deriving Lean.ToExpr

def Query.compare (q : Query) (x : V) : Option Bool :=
  if q.objectFirst then BinaryScript.primitiveEq x q.operand.normalized
  else BinaryScript.primitiveEq q.operand.normalized x

abbrev Answer := Objects.Outcome State Bool

def finish (q : Query) : Outcome → Option Answer
  | (.normal x,t) => do pure (.normal (← q.compare x),t)
  | (.throwValue e,t) => some (.throwValue e,t)
  | (.typeError,t) => some (.typeError,t)

inductive Final (q : Query) : Outcome → Answer → Prop where
  | compared : q.compare x = some b → Final q (.normal x,t) (.normal b,t)
  | thrown : Final q (.throwValue e,t) (.throwValue e,t)
  | typeError : Final q (.typeError,t) (.typeError,t)

theorem finish_iff : finish q out = some result ↔ Final q out result := by
  constructor
  · intro hit
    obtain ⟨c,t⟩ := out
    cases c with
    | normal =>
      obtain ⟨_,eq,last⟩ := unpack hit
      cases last; exact .compared eq
    | throwValue => cases hit; exact .thrown
    | typeError => cases hit; exact .typeError
  · intro hit
    cases hit with
    | compared eq => exact repack eq rfl
    | thrown | typeError => rfl

def compare (body : Body) (h : World) (q : Query) : Option Answer := do
  guard (Objects.search h 1 hookKey 1 = some (some ⟨1,body.descriptor⟩))
  guard (h.extra.count < 9007199254740991)
  finish q (← convert body h)

def Compared (body : Body) (h : World) (q : Query) (out : Answer) : Prop :=
  Rig body h ∧ h.extra.count < 9007199254740991 ∧
  ∃ raw, Objects.Conversion.Exotic.Converts (ops body) symbol h none target raw ∧
    Final q raw out

theorem compare_iff : compare body h q = some result ↔ Compared body h q result := by
  constructor
  · intro hit
    obtain ⟨_,rig,more⟩ := unpack hit
    obtain ⟨_,exactCount,more⟩ := unpack more
    obtain ⟨raw,converted,last⟩ := unpack more
    have good := allowed rig
    exact ⟨good,allowed exactCount,raw,convert_iff.mp converted,finish_iff.mp last⟩
  · rintro ⟨rig,exactCount,raw,converted,last⟩
    unfold Rig at rig
    exact repack (permit rig) (repack (permit exactCount)
      (repack (convert_iff.mpr converted) (finish_iff.mpr last)))

theorem Compared.after (ok : Compared body h q out) : Final q (observed body h) out := by
  obtain ⟨rig,_,_,converted,last⟩ := ok
  rw [precise rig converted] at last
  exact last

theorem Compared.unique (a : Compared body h q out) (b : Compared body h q other) :
    out = other := Option.some.inj ((compare_iff.mpr a).symm.trans (compare_iff.mpr b))

theorem Compared.post (ok : Compared body h q out) :
    out.2 = (observed body h).2 := by
  have same {raw : Outcome} (step : Final q raw out) : out.2 = raw.2 := by
    cases step <;> rfl
  exact same ok.after

theorem Compared.abrupt (ok : Compared body h q out)
    (e : (observed body h).1 = .throwValue x) :
    out = (.throwValue x,(observed body h).2) := by
  have abrupt {raw : Outcome} (step : Final q raw out) (thrown : raw.1 = .throwValue x) :
      out = (.throwValue x,raw.2) := by
    cases step <;> cases thrown
    rfl
  exact abrupt ok.after e

theorem no_fallback (ok : Compared .relay h q out)
    (value : h.extra.ret = .object i) :
    out = (.typeError,World.push h (.invoke target [defaultArg])) := by
  obtain ⟨rig,_,_,converted,last⟩ := ok
  rw [returned_object converted rig value] at last
  cases last; rfl

theorem hint_pair (side : Bool) :
    Query.compare ⟨side,.boolean true⟩ (num 1) = some true := by
  cases side <;> rfl

end JsProof.Test262.EqualityHook
