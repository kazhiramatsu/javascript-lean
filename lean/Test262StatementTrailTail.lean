import Test262TryLoopTrace
import Test262BlockAbruptSequence
import Test262VariableHoistCells
import Test262GeneratorMetaEval

/-!
ECMA-262 edition 16 §§14.2, 14.4 and 14.7.3. A finite run of empty statements preserves any earlier value. A false while test has a present undefined value and bypasses every possible debugger action. A bare var produces an empty value after a successful read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementTrail
open Objects (Object)
open GeneratorMeta (flag key num str truth unpack repack)
open BlockAbrupt (follow)
open TryFlow (Action empty)
variable {S V : Type}

def blanks : Nat → Action S V
  | 0 => empty
  | n+1 => follow empty (blanks n)

theorem no_action (n) (s : S) : blanks (V := V) n s = some (.normal none,s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact repack (x := (.normal none,s)) rfl (repack ih rfl)

theorem retain (n) {a : Action S V} {s t x} (prev : a s = some (.normal (some x),t)) :
    follow a (blanks n) s = some (.normal (some x),t) :=
  BlockAbrupt.empty_fills prev (no_action ..)

def loop (body : Action S Objects.Value) : TryLoop.Loop S Objects.Value :=
  ⟨fun _ => some (truth (flag false)),body,some⟩

theorem skipped (body : Action S Objects.Value) (s : S) :
    TryLoop.Trace (loop body) 1 true .undef s (.normal (some .undef),s) :=
  .done (.stopped rfl)

theorem budget (body : Action S Objects.Value) (s : S) (fuel : Nat) :
    (loop body).run fuel true .undef s =
      if 1 ≤ fuel then some (.normal (some .undef),s) else none :=
  (skipped body s).exact fuel

abbrev Op := Action Object Objects.Value

def directive (strict : Bool) : Op :=
  if strict then TryFlow.value (str "use strict") else empty

def before (strict : Bool) : Option Objects.Value :=
  if strict then some (str "use strict") else none

theorem empty_script (strict : Bool) (n) (g : Object) :
    follow (directive strict) (blanks n) g = some (.normal (before strict),g) := by
  cases strict
  · exact no_action (n+1) g
  · exact retain (a := directive true) n rfl

theorem skip_script (strict : Bool) (body : Op) (g : Object) :
    follow (directive strict) ((loop body).run 1 true .undef) g =
      some (.normal (some .undef),g) := by
  have d : directive strict g = some (.normal (before strict),g) := by cases strict <;> rfl
  exact BlockAbrupt.present_wins d
    (TryLoop.run_iff.mpr ⟨1,Nat.le_refl _,skipped body g⟩)

def global := VariableHoist.allocate false [key "a"]

def bind (v : Objects.Value) : Op := fun g => do
  let h ← LexicalDynamic.put g (key "let") v
  pure (.normal (some v),h)

def readBinding (x : String) : Op := fun g => do
  let some (.data v _ _ _) := g.own (key x) | none
  pure (.normal (some v),g)

def visible (n : Nat) := global.put (key "let") (.fresh (num n))

def escaped (n : Nat) :=
  follow (follow (follow (bind (num n)) (readBinding "let")) (readBinding "a")) empty

theorem escaped_changes (n) :
    (visible n).own (key "a") = some (.data .undef true true false) ∧
    (visible n).own (key "let") = some (.fresh (num n)) ∧
    escaped n global = some (.normal (some .undef),visible n) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.StatementTrail
