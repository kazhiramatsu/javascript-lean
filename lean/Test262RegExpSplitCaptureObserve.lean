import Test262RegExpSplitCaptureCall

/-! Follow the real instance path from the captured this to the
constructor's prototype. The original receiver must be the first
argument by identity. The observed flags come from the call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitCapture
open Objects
open Values (Text Datum)
open StringScripts (World getter)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpClosures (localVar)
open RegExpExecArguments (read Saw saw)
open RegExpConstructor (protoKey)

inductive Expected where
  | flags (text : Text)
  | pair (length : Datum) (text : Text)
  deriving Lean.ToExpr

def instanceOf (s : Site) (h : World) (self : ObjectId) : Bool :=
  resolve h s.path &&
  match StringMutation.read h s.fn protoKey with
  | some (.object p,_) => decide (Lineage.contains h self p = some true)
  | _ => false

def InstanceOf (s : Site) (h : World) (self : ObjectId) :=
  Resolved h s.path ∧ ∃ p, Get getter h s.fn protoKey (.object s.fn) 3 (.normal (.object p),h) ∧
    Reach h self p

theorem instance_of (ok : instanceOf s h self = true) : InstanceOf s h self := by
  obtain ⟨found,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨resolved found,?_⟩
  cases actual : StringMutation.read h s.fn protoKey with
  | none => rw [actual] at hit;cases hit
  | some p =>
    obtain ⟨v,t⟩ := p
    rw [actual] at hit
    cases v with
    | primitive | symbol => cases hit
    | object j =>
      obtain rfl := RegExpExecReuse.preserved actual
      exact ⟨j,StringMutation.read_iff.mp actual,
        (Lineage.contains_iff (of_decide_eq_true hit)).mp rfl⟩

def arg0 (s : Site) (i : ObjectId) : Lookup :=
  ⟨i,Assign.indexKey 0,.object s.receiver⟩

def inspect (s : Site) (h : World) : Sink → Expected → Bool
  | .flags name,.flags x => decide (localVar h name = some (.primitive (.text x)))
  | .pair name argv,.pair n x =>
    match localVar h name,localVar h argv with
    | some (.object self),some (.object i) =>
      instanceOf s h self && read h i Assign.lengthKey n &&
      (arg0 s i).check h && read h i (Assign.indexKey 1) (.text x)
    | _,_ => false
  | _,_ => false

inductive Observed (s : Site) (h : World) : Sink → Expected → Prop where
  | flags : localVar h name = some (.primitive (.text x)) → Observed s h (.flags name) (.flags x)
  | pair : localVar h name = some (.object self) → localVar h argv = some (.object i) →
      InstanceOf s h self → Saw h i Assign.lengthKey n → (arg0 s i).Read h →
      Saw h i (Assign.indexKey 1) (.text x) → Observed s h (.pair name argv) (.pair n x)

theorem observed (hit : inspect s h sink expected = true) : Observed s h sink expected := by
  unfold inspect at hit
  split at hit
  next => exact .flags (of_decide_eq_true hit)
  next =>
    split at hit
    next self i a b =>
      obtain ⟨left,last⟩ := Bool.and_eq_true_iff.mp hit
      obtain ⟨prior,first⟩ := Bool.and_eq_true_iff.mp left
      obtain ⟨check,size⟩ := Bool.and_eq_true_iff.mp prior
      exact .pair a b (instance_of check) (saw size) (Lookup.read first) (saw last)
    next => cases hit
  next => cases hit

end JsProof.Test262.RegExpSplitCapture
