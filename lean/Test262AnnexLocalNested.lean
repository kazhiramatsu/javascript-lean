import Test262AnnexLocalArguments

/-!
A var replacement in the nested block would conflict with the outer lexical declaration. The inner function exists in the heap and retains its own return code, while the saved reference from the enclosing block still invokes its earlier code. The separate read probes exercise two try statements around the publication.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

def outer (n : Nat) : Block := ⟨.block,.number n⟩

theorem shadows (a b : Nat) (s : State)
    (outerStep : Entered .caller [] (outer a) s t)
    (innerStep : Entered .caller [.block .f] (outer b) t u) :
    get u .caller .f = some (enter s (.number a)).localF ∧
    invoke u (enter s (.number a)).localF = some (num a) ∧
    invoke u (enter t (.number b)).localF = some (num b) ∧
    (allocate s (.number a)).1 < (allocate t (.number b)).1 := by
  have yes : Eligible [] .f := fun _ h => nomatch h
  have no : ¬ Eligible [.block .f] .f := fun h => h _ (.head _) rfl
  cases outerStep with
  | keep _ blocked => exact False.elim (blocked yes)
  | publish _ _ copy =>
    cases innerStep with
    | publish _ conflict => exact False.elim (no conflict)
    | keep =>
      have saved := AnnexScript.installed copy
      exact ⟨copy.target,(saved.alloc (.number b)).2,
        AnnexEval.newly_callable _ (.number b),saved.older (.number b)⟩

def nested (a b : Nat) : Option (List V) := do
  let s ← prepare .caller [] .block {}
  let t ← enterBlock .caller [] (outer a) s
  let u ← enterBlock .caller [.block .f] (outer b) t
  let v ← get u .caller .f
  pure [← invoke u v]

theorem nest (a b : Nat) : nested a b = some [num a] := by
  let s : State := {locals := {main := some .undef}}
  let t := { (allocate s (.number a)).2 with locals :=
    {main := some (.object (allocate s (.number a)).1)} }
  let u := (allocate t (.number b)).2
  have left : enterBlock .caller [] (outer a) s = some t := rfl
  have right : enterBlock .caller [.block .f] (outer b) t = some u := rfl
  have found := shadows a b s (enter_iff.mp left) (enter_iff.mp right)
  change (do
    let v ← get u .caller .f
    pure [← invoke u v]) = _
  rw [found.1]
  change (do pure [← invoke u (enter s (.number a)).localF]) = _
  rw [found.2.1]
  rfl

/-- The two catches assign an exception only on an unresolvable read.
The grammar has no enclosing global f. -/
inductive Capture where
  | untouched | referenceError
  deriving DecidableEq

def attempt (s : State) :=
  match get s .caller .f with
  | some _ => Capture.untouched
  | none => Capture.referenceError

theorem caught (s : State) : attempt s = .referenceError ↔ get s .caller .f = none := by
  rw [attempt]
  cases get s .caller .f <;> simp

def observed (form : Form) : Option (List V) := do
  let s ← prepare .caller [] form {}
  let first := attempt s
  let t ← enterBlock .caller [] ⟨form,.undef⟩ s
  let next := attempt t
  guard (first = .untouched ∧ next = .untouched)
  pure [.undef,.undef]

theorem readback (form : Form) :
    ∃ s t, prepare .caller [] form {} = some s ∧
      get s .caller .f = some .undef ∧
      enterBlock .caller [] ⟨form,.undef⟩ s = some t ∧
      get t .caller .f = some (enter s .undef).localF ∧
      attempt s = .untouched ∧ attempt t = .untouched ∧
      observed form = some [.undef,.undef] := by
  cases form <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AnnexLocal
