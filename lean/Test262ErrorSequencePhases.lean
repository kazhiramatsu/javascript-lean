import Test262ErrorCauseInstall
import Test262ErrorAbruptGetter

/-!
ECMA-262 §§20.5.1.1, 20.5.7.1.1, 20.5.8.1 (16th edition). The ordinary prototype read and fresh allocation precede message conversion. Only normal message completion enters cause installation. Only a normal cause completion may start iteration, for any choice of iterator semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)

abbrev V := Objects.Value

variable {S : Type}

abbrev Finish (S : Type) := ObjectId → Heap S → Option (Outcome S V)

def afterMessage (access : ErrorCause.Access S) (i : ObjectId) (options : V)
    (post : Finish S) (h : Heap S) :=
  Outcome.after (ErrorCause.install access h i options) fun _ t => post i t

def phases (op : Strings.Ops S) (access : ErrorCause.Access S)
    (i : ObjectId) (message options : V) (post : Finish S) (h : Heap S) :=
  Outcome.after (ErrorAbrupt.initMessage op h i message) fun _ t =>
    afterMessage access i options post t

def Completed (op : Strings.Ops S) (access : ErrorCause.Access S)
    (i : ObjectId) (message options : V) (post : Finish S) (h : Heap S) :=
  Outcome.Then (ErrorAbrupt.initMessage op h i message) fun _ t =>
    Outcome.Follows (ErrorCause.Installed access t i options) fun _ u out => post i u = some out

theorem phases_iff {op : Strings.Ops S} {access : ErrorCause.Access S} {post : Finish S} :
    phases op access i message options post h = some out ↔
      Completed op access i message options post h out := by
  refine Outcome.then_iff (next:=fun _ t =>
    Outcome.Follows (ErrorCause.Installed access t i options) fun _ u out => post i u = some out) ?_
  intro _ t
  exact Outcome.after_iff (fun _ => ErrorCause.install_iff) (fun _ _ => Iff.rfl)

theorem no_options_or_iterator {op : Strings.Ops S} {h t : Heap S} (given : v ≠ Objects.Value.undef)
    (abrupt : Strings.toText op h v = some (.throwValue x,t))
    (access : ErrorCause.Access S) (options : V) (post : Finish S) (i : ObjectId) :
    phases op access i v options post h = some (.throwValue x,t) := by
  unfold phases
  rw [ErrorAbrupt.initMessage,ite_eq_right given,abrupt]
  rfl

theorem no_options_or_iterator_typeError {op : Strings.Ops S} {h t : Heap S}
    (given : v ≠ Objects.Value.undef) (abrupt : Strings.toText op h v = some (.typeError,t))
    (access : ErrorCause.Access S) (options : V) (post : Finish S) (i : ObjectId) :
    phases op access i v options post h = some (.typeError,t) :=
  Outcome.error (ErrorAbrupt.rejected v i given abrupt) _

theorem no_iterator {op : Strings.Ops S} {h t u : Heap S} {access : ErrorCause.Access S}
    (first : ErrorAbrupt.initMessage op h i v = some (.normal (),t))
    (abrupt : ErrorCause.install access t i options = some (.throwValue x,u)) (post : Finish S) :
    phases op access i v options post h = some (.throwValue x,u) :=
  phases_iff.mpr (.normal first (.thrown (ErrorCause.install_iff.mp abrupt)))

def invoke (op : Strings.Ops S) (access : ErrorCause.Access S) (call : Calls S)
    (h : Heap S) (ctor : ObjectId) (message options : V) (post : Finish S) : Option (Outcome S V) := do
  let (.normal (.object p),a) ← Objects.get call h ctor (varKey "prototype") (.object ctor) 1 | none
  let (i,b) := a.allocate (ErrorRender.make p none)
  phases op access i message options post b

theorem allocated {h : Heap S} {call : Calls S}
    (proto : Get call h ctor (varKey "prototype") (.object ctor) 1 (.normal (.object p),h))
    (op : Strings.Ops S) (access : ErrorCause.Access S) (v options : V) (post : Finish S) :
    invoke op access call h ctor v options post =
      phases op access h.nodes.length v options post (h.allocate (ErrorRender.make p none)).2 := by
  rw [invoke,get_iff.mp proto]
  rfl

end JsProof.Test262.ErrorSequence
