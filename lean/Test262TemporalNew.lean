import Test262TemporalAPI
import Test262Constructors

/-!
Only intrinsic methods of Temporal are eligible. The two assertions may
appear in either order. Neither executes the target method, so their
resolutions may be repeated from the same initial intrinsic library.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalNew
open Values Constructors

structure Program where
  probeFirst : Bool
  probe : Path
  invocation : Attempt
  deriving Lean.ToExpr

def methods (p : Path) : Properties.Table :=
  match p.names with
  | "Temporal" :: family :: _ => TemporalAPI.methods family
  | _ => []

def check (p : Program) : Bool :=
  (Constructors.lookup (methods p.probe) p.probe.names).isSome &&
    p.invocation.check (methods p.invocation.target)

def Tried (p : Program) : Prop :=
  ∀ now start, EvaluateNew (methods p.invocation.target) now p.invocation start .typeError
    (evaluate start p.invocation.arguments).2

def Probed (p : Program) : Prop := PassedProbe (methods p.probe) .sameValue p.probe

inductive Completed (p : Program) : Prop where
  | probeThenNew : p.probeFirst = true → Probed p → Tried p → Completed p
  | newThenProbe : p.probeFirst = false → Tried p → Probed p → Completed p

theorem verified {p : Program} (ok : check p = true) : Completed p := by
  rw [check,Bool.and_eq_true] at ok
  have probe : Probed p := (probe_iff _ _ _).mp ok.1
  have tried : Tried p := Attempt.run ok.2
  cases order : p.probeFirst with
  | true => exact .probeThenNew order probe tried
  | false => exact .newThenProbe order tried probe

theorem invalidNewTarget {p : Program} (completed : Completed p) :
    ∃ m, m ∈ methods p.probe ∧ m.owner ++ [m.key] = p.probe.names ∧
      ¬ Constructible (.method m) ∧ HelperReturns (.method m) false ∧ Tried p := by
  have both : Probed p ∧ Tried p := by
    cases completed with
    | probeThenNew _ a b | newThenProbe _ b a => exact ⟨a,b⟩
  obtain ⟨⟨m,_,hit,_,_⟩,tried⟩ := both
  obtain ⟨mem,_,_,names⟩ := hit.member
  exact ⟨m,mem,names,method_not_constructor m,helper_false m,tried⟩

private abbrev Tokens := List Source.Kind
private abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

private def member : Reader Path
  | .word "Temporal" :: .dot :: .word x :: .dot :: .word "prototype" :: .dot ::
      .word key :: ts => some (⟨"Temporal",[x,"prototype",key]⟩,ts)
  | .word "Temporal" :: .dot :: .word x :: .dot :: .word key :: ts =>
    some (⟨"Temporal",[x,key]⟩,ts)
  | _ => none

private def finish : Reader (Option Text)
  | .rp :: .semi :: tail => some (none,tail)
  | .comma :: .text msg :: .rp :: .semi :: tail => some (some msg,tail)
  | _ => none

private def request : Reader Path
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" :: .lp :: ts => do
    let (p,.rp :: .comma :: .word "false" :: more) ← member ts | none
    let (_,tail) ← finish more
    return (p,tail)
  | _ => none

private def invocation : Reader Attempt
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .lp :: .rp :: .question :: .lc :: .word "new" :: ts => do
    let (p,.lp :: .rp :: .semi :: .rc :: more) ← member ts | none
    let (message,tail) ← finish more
    return (⟨none,.arrow,p,[],message⟩,tail)
  | _ => none

def parse (ts : Arrow.Tokens) : Option Program := do
  let body := ts.map Source.Token.kind
  match request body with
  | some (p,rest) =>
    let (a,[]) ← invocation rest | none
    return ⟨true,p,a⟩
  | none =>
    let (a,rest) ← invocation body
    let (p,[]) ← request rest | none
    return ⟨false,p,a⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Arrow.Lexed strict effective ts ∧ parse ts = some p ∧ Completed p

theorem pass {src header body : String} {ts : Arrow.Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,Arrow.lexed bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.TemporalNew
