import FlowEvalLexicalEnter
import FlowEvalStrictnessHandler
import Test262EvalLexicalInvoke

/-!
The checker for premature access is derived from the actual invocation
and a constructor check on its thrown value. A normal request must have
the declared shape and finish with the exact directive completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalLexicalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store functions)
open EvalLexical (State Declaration Kind enter leave select)
variable {s t u : State} {caller strict direct flag : Bool} {v e : V}
  {d : Declaration} {name : String}
open EvalLexical (Body initializedState boundValue raw inner)
variable {text : Text} {site : EvalResult.Site} {out : EvalResult.Completion}
open EvalLexical (Request Called Premature Family)
open EvalStrictness (inherited ctor)
variable {q : Request} {family : Family}


theorem required {A : Type} {p : Prop} [Decidable p] {x : Code State A} {a : A} :
    Trace (require p x) s a t ↔ p ∧ Trace x s a t :=
  Flow.VM.execution_iff.trans (require_iff.trans (and_congr Iff.rfl Flow.VM.execution_iff.symm))

theorem chosen {A B : Type} {f : Option A} {k : A → Code State B} {a : B} :
    Trace (fetch f k) s a t ↔ ∃ x, f = some x ∧ Trace (k x) s a t := by
  cases f with
  | none =>
    rw [Trace,trace_iff]
    exact ⟨(fun bad => nomatch bad),fun ⟨_,bad,_⟩ => nomatch bad⟩
  | some v =>
    constructor
    · exact fun hit => ⟨v,rfl,hit⟩
    · rintro ⟨x,eq,hit⟩;cases eq;exact hit

def examine (e : V) := realm.lift id (EvalStrictnessComposition.examine e)

theorem examine_iff :
    Trace (examine e) s () t ↔ inherited e s.realm = some (.object ctor) ∧ t = s := by
  rw [examine,Trace,lift_trace]
  constructor
  · rintro ⟨look,reset⟩
    obtain ⟨hit,eq⟩ := EvalStrictnessComposition.examine_iff.mp look
    rw [eq,realm.put_read] at reset
    exact ⟨hit,reset.symm⟩
  · rintro ⟨hit,rfl⟩
    exact ⟨EvalStrictnessComposition.examine_iff.mpr ⟨hit,rfl⟩,realm.put_read _⟩

def catchError (x : Code State EvalResult.Completion) : Code State V :=
  x.bind fun
    | .thrown e => (examine e).bind fun _ => .done e
    | _ => .blocked "expected ReferenceError"

theorem catchError_iff {x} :
    Trace (catchError x) s e t ↔
      Trace x s (.thrown e) t ∧ inherited e t.realm = some (.object ctor) := by
  rw [catchError,bind_iff]
  constructor
  · rintro ⟨result,u,raised,rest⟩
    cases result with
    | thrown v =>
      obtain ⟨w,checked,returned⟩ := then_iff.mp rest
      obtain ⟨look,rfl⟩ := examine_iff.mp checked
      obtain ⟨rfl,rfl⟩ := done_iff.mp returned
      exact ⟨raised,look⟩
    | _ => cases trace_iff.mp rest
  · rintro ⟨raised,look⟩
    exact ⟨_,_,raised,then_iff.mpr ⟨_,examine_iff.mpr ⟨look,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def noInit (caller : Bool) (q : Request) : Code State V :=
  fetch (inner q.text) fun p => require (p.early = true) <|
    catchError (invoke (q.site caller) q.text)

theorem noInit_iff : Trace (noInit caller q) {} e t ↔ Premature caller q e t := by
  rw [noInit,chosen]
  constructor
  · rintro ⟨⟨flag,early,d⟩,parsed,hit⟩
    obtain ⟨on,caught⟩ := required.mp hit
    change early = true at on
    subst early
    obtain ⟨invoked,get⟩ := catchError_iff.mp caught
    rw [Trace,trace_iff,invoke_eq] at invoked
    have eq := (Option.some.inj (invoked.symm.trans
      (EvalLexical.premature parsed {} (q.site caller))))
    refine ⟨⟨flag,d,parsed,AnnexConflict.text_sound parsed,invoked,?_⟩,get⟩
    cases (Prod.mk.inj eq).2
    exact ⟨rfl,rfl⟩
  · rintro ⟨⟨flag,d,parsed,_,invoked,_⟩,caught⟩
    exact ⟨_,parsed,required.mpr ⟨rfl,catchError_iff.mpr
      ⟨trace_iff.mpr ((invoke_eq ..).trans invoked),caught⟩⟩⟩

def call (caller : Bool) (family : Family) (name : String) (flag : Bool)
    (q : Request) : Code State Unit :=
  fetch (inner q.text) fun p =>
    require (p.directive = flag ∧ p.early = false ∧ p.decl.name = name ∧
      p.decl.kind.family = family) <|
      (invoke (q.site caller) q.text).bind fun result =>
        require (result = EvalResult.transfer (raw flag)) (.done ())

theorem call_iff : Trace (call caller family name flag q) s () t ↔
    Called caller s family name flag q t := by
  rw [call,chosen]
  constructor
  · rintro ⟨⟨dir,early,⟨x,k⟩⟩,parsed,hit⟩
    obtain ⟨⟨on,late,id,kind⟩,ran⟩ := required.mp hit
    dsimp only at on late id kind
    subst dir;subst early;subst x
    obtain ⟨c,u,invoked,accepted⟩ := bind_iff.mp ran
    obtain ⟨rfl,done⟩ := required.mp accepted
    cases (done_iff.mp done).2
    rw [Trace,trace_iff,invoke_eq] at invoked
    have eq := Option.some.inj (invoked.symm.trans (EvalLexical.invokes parsed _ _))
    exact ⟨⟨k,kind,parsed,AnnexConflict.text_sound parsed,(Prod.mk.inj eq).2⟩,invoked⟩
  · rintro ⟨⟨k,kind,parsed,_⟩,invoked⟩
    exact ⟨_,parsed,required.mpr ⟨⟨rfl,rfl,rfl,kind⟩,bind_iff.mpr
      ⟨_,_,trace_iff.mpr ((invoke_eq ..).trans invoked),
        required.mpr ⟨rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem restores (run : Trace (call caller family name flag q) s () t) :
    t.active = s.active ∧ t.next = s.next + 1 ∧
      ∀ i, i < s.next → LexicalInit.lookup i t.memory = LexicalInit.lookup i s.memory :=
  (call_iff.mp run).restore

end JsProof.Test262.EvalLexicalComposition
