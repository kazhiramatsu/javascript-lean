import Test262SmClassRejectCall
import Test262SmClassRejectNew
import Test262Reflexivity

/-!
Only the exact TypeError assertions are admitted. Each body has a mode-independent proof of the prescribed failure, followed by a fresh caught exception of the expected intrinsic type in the harness heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassReject
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

open SmIntrinsicError (next)
open TryCatch (World)

inductive Caught : Nat → World → World → Prop
  | done : Caught 0 h h
  | more : Checked .typeError h u → Caught n u t → Caught (n+1) h t

theorem checked (n : Nat) {h} (ready : Ready h) : ∃ t, Caught n h t := by
  induction n generalizing h with
  | zero => exact ⟨_,.done⟩
  | succ n ih =>
    obtain ⟨_,tail⟩ := ih (ready.after _)
    exact ⟨_,.more (ready.checked _) tail⟩

theorem Caught.post {n h t} (ok : Caught n h t) :
    t.nodes.length = h.nodes.length+n ∧ ∀ i o, h.node i = some o → t.node i = some o := by
  induction ok with
  | done => exact ⟨rfl,fun _ _ old => old⟩
  | more first _ ih =>
    obtain ⟨len,_,keep⟩ := first.effects
    exact ⟨by rw [ih.1,len,Nat.add_assoc,Nat.add_comm 1],fun _ _ old => ih.2 _ _ (keep _ _ old)⟩

def Reasons : Program → Prop
  | .classes x y => ClassesCalled x y
  | .thunk name => ∀ strict, WithoutNew strict name
  | .strings a b c n => Invalid a b c n

def Runs (p : Program) := Reasons p ∧ ∃ t, Caught p.count HarnessSelf.initial t

theorem complete (p : Program) : Runs p := by
  refine ⟨?_,checked p.count SmIntrinsicError.initial⟩
  cases p with
  | classes => exact classes ..
  | thunk => exact fun strict => thunk strict _
  | strings => exact strings ..

-- This finite syntax has no unchecked test expressions. Every admitted
-- source has an execution. The executable observer visits the same gates.
def typeError {α} : Option (Outcome Unit α) → Bool
  | some (.typeError,_) => true
  | _ => false

def constructors : CallSequence.Constructors Unit := ⟨fun _ _ => false,fun _ _ _ _ => none⟩

def approved : Program → Bool
  | .classes x y =>
    typeError (CallSequence.dispatch (onDefault 5) (first x) (callee (.object 5)) []) &&
    typeError (CallSequence.dispatch (onDefault 9) (second x y) (callee (.object 9)) [])
  | .thunk name =>
    typeError (CallSequence.dispatch (onDefault 6) (prepared name) (invocation false) []) &&
    typeError (CallSequence.dispatch (onDefault 6) (prepared name) (invocation true) [])
  | .strings a b c n =>
    typeError (CallSequence.construct constructors arrayRealm (string a) [expansion]) &&
    typeError (CallSequence.construct constructors done.2.heap (string b) []) &&
    typeError (CallSequence.construct constructors done.2.heap (string c) [one n])

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · exact fun _ => complete _
  · intro exec
    have reason := exec.1
    cases p with
    | classes x y =>
      change ClassesCalled x y at reason
      rw [approved,CallSequence.dispatch_iff.mpr reason.base.dispatch,
        CallSequence.dispatch_iff.mpr reason.child.dispatch];rfl
    | thunk name =>
      rw [approved,CallSequence.dispatch_iff.mpr ((reason false).dispatch (onDefault 6)),
        CallSequence.dispatch_iff.mpr ((reason true).dispatch (onDefault 6))];rfl
    | strings a b c n =>
      change Invalid a b c n at reason
      rw [approved,CallSequence.construct_iff.mpr (reason.first constructors),
        CallSequence.construct_iff.mpr (reason.second constructors),
        CallSequence.construct_iff.mpr (reason.third constructors)];rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassReject
