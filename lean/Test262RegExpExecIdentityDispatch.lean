import Test262RegExpExecIdentityReceiver

/-! A missing flags lookup is independent of the global getter. In
particular even an arbitrary replacement getter cannot affect this
execution. The callee returns the captured value without coercion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecIdentity
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpCallableResult (matchPath)
open RegExpIterator (functionPrototype)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpExecFallback (Atom Expected loop Looped looped start)
open PrimitiveHome (key)
open Strings.Protocol (flags)
open Objects.RegExpMatches (Executed)

def library (x : Frame) (captured : Objects.Value) (g : Calls State) :=
  { RegExpCallableResult.ops x.fn (.captured captured) with
    exec.getter := fun fn receiver args h =>
      if fn = x.get then g fn receiver args h else StringScripts.getter fn receiver args h }

def getter : Calls State := fun _ _ _ h => (.normal (.primitive (.flag false)),h)

def outcome : Objects.Value → Objects.Completion Objects.Value
  | .object i => .normal (.object i)
  | .primitive .null => .normal (.primitive .null)
  | _ => .typeError

def absent (x : Frame) := Search x.heap x.id flags 3 none

theorem result (x : Frame) (v : Objects.Value) :
    (RegExpExec.accept v x.heap).map RegExpUnit.external = (outcome v,x.heap) := by
  cases v with
  | object | symbol => rfl
  | primitive d => cases d <;> rfl

theorem identity_iff :
    outcome v = .normal w ↔ w = v ∧ (v = .primitive .null ∨ ∃ i, v = .object i) := by
  constructor
  · intro yes
    cases v with
    | object => cases yes; exact ⟨rfl,.inr ⟨_,rfl⟩⟩
    | symbol => cases yes
    | primitive d =>
      cases d <;> cases yes
      exact ⟨rfl,.inl rfl⟩
  · rintro ⟨rfl,rfl|⟨_,rfl⟩⟩ <;> rfl

theorem invalid_iff :
    outcome v = .typeError ↔ v ≠ .primitive .null ∧ ∀ i, v ≠ .object i := by
  constructor
  · intro fail
    constructor
    · intro same; subst v; cases fail
    · intro i same; subst v; cases fail
  · rintro ⟨p,q⟩
    cases v with
    | object => exact False.elim (q _ rfl)
    | symbol => rfl
    | primitive d => cases d <;> first | rfl | exact False.elim (p rfl)

theorem returned (new : Created h x) (g : Calls State) (s : Text) (v : Objects.Value) :
    RegExpExec.Executes (library x v g).exec x.heap x.id s (RegExpExec.accept v x.heap) := by
  have slot : RegExpExec.Read (library x v g).exec x.heap x.id execKey
      (.normal (.object x.fn),x.heap) :=
    ⟨_,Search.own (n := 2) new.installed new.slots.2,.data⟩
  refine RegExpExec.user_result slot (decide_eq_true rfl) ?_
  change (if Objects.Value.object x.fn = .object x.fn then _ else none) = _
  rw [ite_eq_left rfl]; rfl

theorem unchanged (new : Created h x) (miss : absent x)
    (valid : Strings.allowed s = true) (v : Objects.Value) (g : Calls State) :
    Executed (library x v g) x.heap (.object x.id) (text s) (outcome v,x.heap) := by
  rw [← result]
  exact RegExpExec.no_flags (ops := library x v g) valid miss (returned new g s v)

end JsProof.Test262.RegExpExecIdentity
