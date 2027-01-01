import FlowConstructorCheckDirect

/-!
A list of direct new assertions threads the explicit argument cursor
through every caught rejection. The assertion after a normal return
cannot supply a substitute TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DirectConstructorComposition
open DirectConstructors ConstructorCheck
open Values (Number)
open Flow (Runs)

variable {library : DirectConstructors.Library} {now : Number} {s : DirectConstructors.Statement}
  {sys : Flow.System Nat Empty Unit} {n m : Nat} {out : Verdict} {strict : Bool}
  {xs ys : List DirectConstructors.Statement}

def compile (library : DirectConstructors.Library) (now : Number)
    (xs : List DirectConstructors.Statement) : Code Unit :=
  Flow.Series.compile (assertion library now) xs

theorem compiled_iff : Runs sys (compile library now xs) n () m ↔
    DirectConstructors.Runs library now xs n m := by
  unfold compile
  induction xs generalizing n with
  | nil => exact ⟨fun run => by cases run; exact .done,fun ok => by cases ok; exact .done⟩
  | cons head tail ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,more⟩
      obtain ⟨_,ran,eq⟩ := assertion_iff.mp first
      exact .next ran eq (ih.mp more)
    · intro ok
      cases ok with
      | next ran eq more => exact ⟨_,assertion_iff.mpr ⟨_,ran,eq⟩,ih.mpr more⟩

theorem trace : Trace (compile library now xs) n () m ↔
    DirectConstructors.Runs library now xs n m := trace_iff.trans compiled_iff

theorem append :
    Trace (compile library now (xs ++ ys)) n () m ↔
      ∃ k, Trace (compile library now xs) n () k ∧ Trace (compile library now ys) k () m :=
  Flow.Series.trace_append

def File (library : DirectConstructors.Library) (xs : List DirectConstructors.Statement) : Prop :=
  ∀ now start, ∃ stop, Trace (compile library now xs) start () stop

theorem file_iff : File library xs ↔
    ∀ now n, ∃ m, DirectConstructors.Runs library now xs n m := by
  constructor
  · intro all time start
    obtain ⟨_,ran⟩ := all time start
    exact ⟨_,trace.mp ran⟩
  · intro all time start
    obtain ⟨_,ran⟩ := all time start
    exact ⟨_,trace.mpr ran⟩

theorem check_iff : DirectConstructors.check library xs = true ↔ File library xs :=
  (runs_iff library xs).trans file_iff.symm

def Pass (library : DirectConstructors.Library) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Arrow.Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ File library ss

theorem pass_iff {effective : String} :
    Pass library strict effective ↔ DirectConstructors.Pass library strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass (library : DirectConstructors.Library) {src header body : String} {ts : Arrow.Tokens}
    {ss : List DirectConstructors.Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : DirectConstructors.check library ss = true) (strict : Bool) :
    Pass library strict (script strict src) :=
  ⟨ts,ss,Arrow.lexed bind comment tokens strict,parsed,nonempty,check_iff.mp ok⟩

end JsProof.Test262.DirectConstructorComposition
