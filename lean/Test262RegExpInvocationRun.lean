import Test262RegExpInvocationInput

/-! This use of @@replace is restricted to empty result lists, with
no renderer. A nonempty list is rejected. Both methods have to call
exec before the mutable captured values are inspected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvocation
open Objects
open RegExpClosures (Reply)

def run (b : Site) : Method → Option Reply
  | .matches => Objects.RegExpMatches.run (ops b.context) b.receiver (.object b.context.id) b.arg
  | .replace s => RegExpReplace.run (ops b.context) RegExpReplace.noHits b.receiver
      (.object b.context.id) b.arg (.primitive (.text s))

def Executed (b : Site) : Method → Reply → Prop
  | .matches => Objects.RegExpMatches.Executed (ops b.context) b.receiver (.object b.context.id) b.arg
  | .replace s => RegExpReplace.Executed (ops b.context) RegExpReplace.noHits b.receiver
      (.object b.context.id) b.arg (.primitive (.text s))

theorem run_iff : run b m = some out ↔ Executed b m out := by
  cases m with
  | «matches» => rw [run,Executed,Objects.RegExpMatches.run_iff]
  | replace => rw [run,Executed,RegExpReplace.run_iff]

def check (p : Program) : Bool :=
  match setup p with
  | some b =>
    match run b p.method with
    | some (.normal _,t) => observe p b.context t
    | _ => false
  | none => false

def Verified (p : Program) :=
  ∃ b v t, Ready p b ∧
    (∀ i s h out, RegExpExec.call (ops b.context).exec i s (.object b.context.fn) h = some out →
      Captured p.names h (.object i) s out) ∧
    Executed b p.method (.normal v,t) ∧ Observed p b.context t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases init : setup p with
  | none => rw [init] at ok;cases ok
  | some b =>
    rw [init] at ok
    dsimp only at ok
    cases hit : run b p.method with
    | none => rw [hit] at ok;cases ok
    | some pair =>
      obtain ⟨code,t⟩ := pair
      rw [hit] at ok
      cases code with
      | typeError | throwValue => cases ok
      | normal v =>
        have valid := ready init
        refine ⟨b,v,t,valid,?_,run_iff.mp hit,observed ok⟩
        obtain ⟨x,fn,u,_,_,_,_,_,bindings,different⟩ := valid
        intro i s h out called
        have same : b.context.names = p.names := congrArg Context.names bindings
        rw [← same]
        exact custom different called


end JsProof.Test262.RegExpInvocation
