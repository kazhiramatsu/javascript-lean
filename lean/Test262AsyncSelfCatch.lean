import Test262AsyncSelfLog

/-!
The flag guard runs before invoking the test. A synchronous throw reaches a catch with the actual updated heap. The replacement $DONE has its own parameter and updates the global called binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

def deliver (strict : Bool) (callback : Action) (e : V) : Action := fun h => do
  guard (fetch strict "$DONE" h = some (.object 37))
  TryCatch.localBlock [("error",e)] callback h

def enabled (strict : Bool) (action : Action) : Action := fun h => do
  let flag ← absent h
  match flag with
  | none => HarnessSelf.failWith missingFlag h
  | some _ =>
    guard (fetch strict "$DONE" h = some (.object 37))
    action h

theorem not_entered (strict : Bool) (action : Action) (h : World)
    (missing : absent h = some none) :
    enabled strict action h = HarnessSelf.failWith missingFlag h := by
  rw [enabled,missing]
  rfl

def forward (strict : Bool) (callback : Action) : Action := fun h => do
  let e ← fetch strict "syncError" h
  deliver strict callback e h

def guarded (strict : Bool) (body callback : Action) : Action :=
  TryFlow.run .undef body (some (TryCatch.catchAs "syncError" (forward strict callback))) none

theorem caught {strict body callback h out} (ok : guarded strict body callback h = some out) :
    TryFlow.Execution .undef body (some (TryCatch.catchAs "syncError" (forward strict callback)))
      none h out := TryFlow.run_iff.mp ok

def seeThrown (strict : Bool) : Action := fun h => do
  let t ← write strict "called" (flag true) h
  let e ← fetch strict "error" t
  assertInstance strict t "Test262Error" e
  let value ← property t e "message"
  let msg ← fetch strict "msg" t
  HarnessSelf.compare .same value msg t

def raise (strict : Bool) : Action := fun h => do
  let .primitive (.text msg) ← fetch strict "msg" h | none
  let (e,t) ← failure strict msg h
  pure (.thrown e,t)

def called (strict : Bool) (msg : Text) : Option World := do
  let h ← withDone strict 37
  let a ← HarnessSelf.declare strict "called" (flag false) h
  let b ← HarnessSelf.declare strict "msg" (.primitive (.text msg)) a
  let t := (b.allocate HarnessSelf.functionObject).2
  let (.normal (some .undef),u) ← enabled strict (guarded strict (raise strict) (seeThrown strict)) t | none
  let value ← fetch strict "called" u
  guard (returns .truth value .undef)
  pure u

def Called (strict : Bool) (msg : Text) (u : World) : Prop :=
  ∃ h a b t, withDone strict 37 = some h ∧ HarnessSelf.declare strict "called" (flag false) h = some a ∧
    HarnessSelf.declare strict "msg" (.primitive (.text msg)) a = some b ∧
    t = (b.allocate HarnessSelf.functionObject).2 ∧
    enabled strict (guarded strict (raise strict) (seeThrown strict)) t = some (.normal (some .undef),u) ∧
    fetch strict "called" u = some (flag true)

theorem observed {strict msg u} (ok : called strict msg = some u) : Called strict msg u := by
  rw [called] at ok
  obtain ⟨h,first,rest⟩ := (Assign.bind_some_iff (x := withDone strict 37)).mp ok
  obtain ⟨a,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,third,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,w⟩,invoke,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest; done
  rename_i v
  cases v <;> try cases rest; done
  rename_i x
  cases x <;> try cases rest; done
  rename_i d
  cases d <;> try cases rest; done
  obtain ⟨test,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have eq : test = flag true := (exact_test .truth test .undef).mp (gate.mp yes)
  exact ⟨h,a,b,_,first,second,third,rfl,invoke,eq ▸ read⟩

end JsProof.Test262.AsyncSelf
