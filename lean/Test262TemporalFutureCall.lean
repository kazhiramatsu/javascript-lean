import Test262TemporalFutureArgument
import Test262TemporalFutureRealm

/-!
Resolve the method before evaluating its arguments. Require a branded
receiver for prototype calls. Compare converts left to right, so only
a bad second argument requires a copy of the valid operand first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

variable {S : Type} {r : Realm} {p : Program} {i : ObjectId} {w u t : World S}
  {x : Text} {a : Trial}

def Needs (p : Program) := p.op = .compare ∨ p.op.member = true

structure Context (r : Realm) (p : Program) (i : ObjectId) (w : World S) : Prop where
  live : Live r p w
  shared : Needs p → Ready r w p.family i

theorem Context.preserved (h : Context r p i w) (e : w.extendsHeap t) :
    Context r p i t := ⟨h.live.preserved e,fun need => (h.shared need).preserved e⟩

inductive Setup (r : Realm) (w : World S) :
    Option TemporalConstruct.Input → ObjectId → World S → Prop where
  | empty : Setup r w none 0 w
  | bind {input i t} : TemporalInvalid.New r w input i t → Setup r w (some input) i t

theorem setup (h : Live r p w) (ok : Checked p) :
    ∃ i t, Setup r w p.binding i t ∧ Context r p i t ∧ w.extendsHeap t := by
  have prepared := ok.prepared
  unfold initialized at prepared
  cases eq : p.binding with
  | none =>
    rw [eq] at prepared
    have simple : p.op = .construct ∨ p.op = .fromString := of_decide_eq_true prepared
    refine ⟨_,_,.empty,⟨h,?_⟩,World.unchanged _⟩
    intro need
    unfold Needs at need
    rcases simple with op|op <;> rw [op] at need <;> rcases need with bad|bad <;> cases bad
  | some input =>
    rw [eq] at prepared
    obtain ⟨_,_,made,ready,e⟩ := TemporalInvalid.new_value r w (x := input) (f := p.family) prepared
    exact ⟨_,_,.bind made,⟨h.preserved e,fun _ => ready⟩,e⟩

def Resolved (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (w : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root (callee r p) (target p.family p.op) ∧
  r.calls (callee r p) = true ∧
  (p.op.member = true → ∀ call,
    Get call w.heap i (key p.op.name) (.object i) 2 (.normal (.object r.fn),w.heap))

def Entry (r : Realm) (p : Program) (i : ObjectId) (a : Trial) (args : List V)
    (w t : World S) :=
  (p.op.member = true → ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require p.family) (.object i) args w.heap k = k i args w.heap) ∧
  (p.op = .compare → Ready r w p.family i ∧ TemporalInvalid.BeforeString r w i a.first t) ∧
  (p.op ≠ .compare → t = w ∧ a.first = true)

theorem entry (ctx : Context r p i w) (good : a.check p.family p.op = true) (args : List V) :
    ∃ t, Entry r p i a args w t ∧ w.extendsHeap t := by
  have branded := fun (m : p.op.member = true) => (ctx.shared (.inr m)).branded
  by_cases compare : p.op = .compare
  · have ready := ctx.shared (.inl compare)
    obtain ⟨t,prior,e⟩ := TemporalInvalid.before a.first ready
    exact ⟨t,⟨fun m _ k => accepted (branded m) args w.heap k,fun _ => ⟨ready,prior⟩,
      fun no => False.elim (no compare)⟩,e⟩
  · rw [Trial.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at good
    exact ⟨w,⟨fun m _ k => accepted (branded m) args w.heap k,fun c => False.elim (compare c),
      fun _ => ⟨rfl,good.1.resolve_right compare⟩⟩,World.unchanged _⟩

def Call (strict : Bool) (env : CalendarId.Host) (r : Realm) (p : Program) (i : ObjectId)
    (x : Text) (a : Trial) (w t : World S) :=
  Resolved strict r p i w ∧ ∃ args u v, Arguments r x w a.input args u ∧
    Entry r p i a args u v ∧ Failure env p.family p.op x v a.input args ∧
    TemporalInvalid.Caught r v t

theorem call (strict : Bool) (env : CalendarId.Host) (ctx : Context r p i w)
    (mem : x ∈ calendars) (ok : a.check p.family p.op = true) :
    ∃ t, Call strict env r p i x a w t ∧ w.extendsHeap t := by
  have good := (Bool.and_eq_true _ _).mp ok
  obtain ⟨args,u,given,wu,fails⟩ := arguments r env w mem good.2
  obtain ⟨v,entered,uv⟩ := entry (ctx.preserved wu) ok args
  have wv := World.append wu uv
  obtain ⟨t,caught,vt⟩ := (ctx.live.preserved wv).caught
  have lookup := fun (m : p.op.member = true) => ctx.live.lookup (ctx.shared (.inr m)) m
  exact ⟨_,⟨⟨ctx.live.resolved strict,ctx.live.callable,lookup⟩,args,u,v,
    given,entered,fails _ uv,caught⟩,World.append wv vt⟩

end JsProof.Test262.TemporalFuture
