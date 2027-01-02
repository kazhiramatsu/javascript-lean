import JModelAsyncBatch
import Test262AsyncPrivateCall

/-!
The receiver and its private name live in the class store. A distinct
ledger receives the new request. Check the closure name on the side
of the invocation selected by the method or generator syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.PrivateMethod
open Test262 AsyncMachine Flow.Linear
open AsyncPrivateCall (Role Ledger create constructorChecks named issue)

variable {W S A B : Type} {w : W} {s t : S} {r : A}

def Changes (w : W) (op : S → Option (A × S)) (s : S) (r : A) (t : S) :=
  Ends (Cell.right.embed (Flow.Plan.action op "unavailable operation")) (w,s) r (w,t)

theorem changes_iff {op : S → Option (A × S)} :
    Changes w op s r t ↔ op s = some (r,t) := by
  rw [Changes,preserved,and_iff_right rfl,action_iff]

def Checks (w : W) (ok : Bool) := Ends (insist ok (.done ())) w () w

theorem checks_iff {ok : Bool} : Checks w ok ↔ ok = true := by
  rw [Checks,checked]
  exact ⟨And.left,fun h => ⟨h,relation.mpr .done⟩⟩

theorem pack {a : Option A} {x : A} {k : A → Option B} {y : B}
    (first : a = some x) (thenRun : k x = some y) : (a >>= k) = some y := by
  rw [first]
  exact thenRun

theorem guarded {q : Prop} [Decidable q] (h : q) : guard q = (some () : Option Unit) :=
  ite_eq_left h

def Invoked (w : W) (p : AsyncPrivateCall.Program) (who : Role)
    (h : AsyncPrivateCall.World) (s : Ledger)
    (ctx : AsyncPrivateCall.Context) (id : Nat) (t : Ledger) :=
  Changes w create h ctx.c ctx.world ∧
  Ends (observe fun u => constructorChecks u ctx.c) ctx.world ctx.fn ctx.world ∧
  Checks w (p.form.generatorBody || named ctx.world ctx.fn) ∧
  Changes w (issue p who) s id t ∧
  Checks w (!p.form.generatorBody || named ctx.world ctx.fn)

theorem invoked_iff {p : AsyncPrivateCall.Program} {who : Role} {h : AsyncPrivateCall.World}
    {s t : Ledger} {ctx : AsyncPrivateCall.Context} {id : Nat} :
    Invoked w p who h s ctx id t ↔
      AsyncPrivateCall.constructor p who h s = some (ctx,id,t) := by
  rw [Invoked,changes_iff,observe_iff,and_iff_left rfl,checks_iff,changes_iff,checks_iff]
  constructor
  · rintro ⟨built,inspected,before,issued,after⟩
    exact pack built (pack inspected (pack (guarded before)
      (pack issued (pack (guarded after) rfl))))
  · intro ok
    obtain ⟨built,inspected,fn,issued⟩ := AsyncPrivateCall.constructor_issued ok
    refine ⟨built,inspected,?_,issued,?_⟩ <;> rw [fn,Bool.or_true]

end JsProof.JSCert.Registered.PrivateMethod
