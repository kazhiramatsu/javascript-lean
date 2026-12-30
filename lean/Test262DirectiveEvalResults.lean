import Test262DirectiveEvalEngine

/-!
Both fresh declarations precede initialization. An early error precedes
both of them. Late literals affect the eval result without changing its
strictness or the values of either installed property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveEval
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number leading active_iff textMessage)
open EvalResult (Site Decoded Engine Performs perform perform_iff)
open Negative

abbrev initial := LexicalDynamic.freshRealm

def inserted (n : Nat) := initial.put pubKey (.fresh (number n))

def normalState (assign : Bool) (i : Inner) :=
  let t := inserted i.n
  if assign then t else
  match i.second with
  | none => t
  | some n => t.put extraKey (.fresh (number n))

def normalResult (assign : Bool) (i : Inner) : EvalResult.Completion :=
  if assign then .normal (number i.n) else statementList .empty i.code

theorem executed (i : Inner) (assign : Bool) :
    execute assign true false i initial = some (normalResult assign i,normalState assign i) := by
  obtain ⟨_,_,k⟩ := i
  cases assign <;> cases k <;> rfl

theorem writes (i : Inner) (assign : Bool) :
    (normalState assign i).own pubKey = some (.fresh (number i.n)) ∧
    (normalState assign i).own extraKey =
      (if assign then none else i.second.map fun n => .fresh (number n)) ∧
    (normalState assign i).own (key "eval") = initial.own (key "eval") := by
  obtain ⟨_,_,k⟩ := i
  cases assign <;> cases k <;> exact ⟨rfl,rfl,rfl⟩

theorem completed {caller : Bool} (parsed : readInner assign src = some i)
    (sloppy : effective caller i.code = false) :
    Names.Permitted (effective caller i.code) (role assign) ∧
    invoke caller assign src initial =
      some (EvalResult.transfer (normalResult assign i),normalState assign i) := by
  refine ⟨public_iff.mpr sloppy,EvalResult.completed (directive := localMode i.code) (p := i) ?_ ?_⟩
  · change decode caller assign src = some (.body (localMode i.code) i)
    rw [decode,parsed]
    change (if effective caller i.code then _ else _) = _
    rw [sloppy];rfl
  · change execute assign true (effective caller i.code) i initial = _
    rw [sloppy];exact executed i assign

def delivered (caller assign : Bool) (i : Inner) : EvalResult.Completion :=
  if effective caller i.code then .syntaxError else EvalResult.transfer (normalResult assign i)

def returned (caller assign : Bool) (i : Inner) : Object :=
  if effective caller i.code then initial else normalState assign i

def Entered (caller assign : Bool) (src : Text) (i : Inner) :=
  Parsed assign src i ∧
  Performs (engine caller assign) true ⟨caller,true⟩ (.primitive (.text src)) initial
    (delivered caller assign i) (returned caller assign i)

theorem performed (caller : Bool) (parsed : readInner assign src = some i) :
    Entered caller assign src i := by
  refine ⟨recovered parsed,perform_iff.mp ?_⟩
  change invoke caller assign src initial = _
  cases mode : effective caller i.code with
  | true =>
    rw [delivered,returned,mode]
    exact (rejected parsed mode _).2
  | false =>
    rw [delivered,returned,mode]
    exact (completed parsed mode).2

theorem no_declarations {i : Inner} (bad : Directive.effective caller i.code = true) :
    delivered caller assign i = .syntaxError ∧
    (returned caller assign i).own pubKey = none ∧
    (returned caller assign i).own extraKey = none := by
  rw [delivered,returned,bad]
  exact ⟨rfl,rfl,rfl⟩

theorem installed (a b : Nat) (code : Body) (last : Body) :
    (normalState false ⟨code ++ (.other :: last),a,some b⟩).own pubKey =
      some (.fresh (number a)) ∧
    (normalState false ⟨code ++ (.other :: last),a,some b⟩).own extraKey =
      some (.fresh (number b)) :=
  ⟨rfl,rfl⟩

/-- Empty declaration completions retain an earlier expression value. -/
theorem retained (value : Text) :
    EvalResult.transfer (statementList .empty [.other,.literal value true,.other]) =
      .normal (.primitive (.text value)) := rfl

end JsProof.Test262.DirectiveEval
