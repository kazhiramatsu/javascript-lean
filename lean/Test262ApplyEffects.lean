import Test262ApplyEffectsRest

/-!
The positive claim is about the complete Script, including the
observed exception class, the target counter, this binding, positional
arguments and returned identity wherever present. Harness assertions
and untouched primordials are part of the fixture. The rest-parameter
case assumes permission to create the empty Function.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

def checkCount (observed : Option Store) (expected : Nat) :=
  match observed with
  | none => false
  | some h => decide (h.extra.count = expected)

def Direct (strict : Bool) (es : Literal) (expected : Exception) : Prop :=
  let (id,h) := initial.allocate (literal es)
  ∃ t, Rejected .function .empty strict h (.object id) expected t ∧ t.extra.calls = []

def directCheck (strict : Bool) (es : Literal) (expected : Exception) :=
  let (id,h) := initial.allocate (literal es)
  (tryInput .function .empty strict h (.object id) expected).isSome

def checkOne (strict : Bool) : Program → Bool
  | .direct es expected => directCheck strict es expected
  | .rejects ps n => checkCount (sequence strict initial ps) n
  | .identity self slots => identical strict self slots
  | .report slots tests => accepted strict slots tests
  | .rest ps n => checkCount (calls strict initial ps) n

def Verified (strict : Bool) : Program → Prop
  | .direct es expected => Direct strict es expected
  | .rejects ps n => ∃ t, AllRejected strict initial ps t ∧
      t.extra.count = n ∧ n = 0 ∧ t.extra.calls = []
  | .identity self slots => SameIdentity strict self slots
  | .report slots tests => Reported strict slots tests
  | .rest ps n => ∃ t, AllRestored strict initial ps t ∧ t.extra.count = n

theorem direct_ok {strict es expected} (ok : directCheck strict es expected = true) :
    Direct strict es expected := by
  have found {x : Option Store} (yes : x.isSome = true) : ∃ t, x = some t := by
    cases x with
    | some t => exact ⟨t,rfl⟩
    | none => cases yes
  obtain ⟨t,eq⟩ := found ok
  have bad := rejected eq
  exact ⟨t,bad,bad.preserved.2⟩

theorem count_ok {observed n} (ok : checkCount observed n = true) :
    ∃ h, observed = some h ∧ h.extra.count = n := by
  cases observed with
  | none => cases ok
  | some h => exact ⟨h,rfl,of_decide_eq_true ok⟩

theorem execute {strict p} (ok : checkOne strict p = true) : Verified strict p := by
  cases p with
  | direct es expected => exact direct_ok ok
  | rejects ps count =>
    obtain ⟨t,run,eq⟩ := count_ok ok
    have all := rejection_trace run
    exact ⟨t,all,eq,eq.symm.trans all.unchanged.1,all.unchanged.2⟩
  | identity self slots => exact same_identity ok
  | report slots tests => exact reported ok
  | rest ps count =>
    obtain ⟨t,run,eq⟩ := count_ok ok
    exact ⟨t,calls_trace run,eq⟩

def check (compile : Bool) (p : Program) :=
  (p.restMode == compile) && (p.requiresCompile == compile) && checkOne false p && checkOne true p

def Pass (compile strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.restMode = compile ∧ p.requiresCompile = compile ∧ Verified strict p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program} {compile : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check compile p = true) (strict : Bool) :
    Pass compile strict (script strict src) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨a,b⟩,sloppy⟩,forced⟩ := ok
  refine ⟨_,_,lexedWith lexAll joined comment lex strict,parsed,a,b,execute ?_⟩
  cases strict
  · exact sloppy
  · exact forced

end JsProof.Test262.ApplyEffects
