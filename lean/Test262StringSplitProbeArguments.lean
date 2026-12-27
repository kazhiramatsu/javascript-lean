import Test262StringSplitRun

/-! ArgumentListEvaluation for pure literals, strict inequality and
immediately invoked closed functions. An explicit third or later
argument must still evaluate. The accepted expressions preserve the
projected heap, including the empty function returning undefined. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplitProbe
open Objects
open Values (Datum)
open StringScripts (World)
open StringSplit (Lookup Applied splitKey splitFn Gate Fields)

inductive Expr where
  | literal (d : Datum)
  | discard (d : Datum)
  | immediate (d : Option Datum)
  | different (x y : Datum)
  deriving Repr, Lean.ToExpr

def Expr.code : Expr → StringCalls.Input
  | .literal d => .plain (.simple (.atom (.datum d)))
  | .discard d => .discarded d
  | .immediate d => .immediate d
  | .different x y => .different x y

def Expr.value : Expr → Datum
  | .literal d => d
  | .discard _ => .undef
  | .immediate d => d.getD .undef
  | .different x y => .flag (!Harness.strict x y)

theorem Expr.pure (e : Expr) (h : World) :
    e.code.eval h = some (.primitive e.value,h) := by cases e <;> rfl

def arguments (xs : List Expr) := xs.map fun x => Objects.Value.primitive x.value

theorem evaluated (xs : List Expr) (h : World) :
    StringCalls.Arguments (xs.map Expr.code) h (arguments xs) h := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (x.pure h) ih

def sep : List Expr → Datum
  | [] => .undef
  | x :: _ => x.value

def limit : List Expr → Datum
  | _ :: y :: _ => y.value
  | _ => .undef

def Called (h : World) (r : Objects.Value) (args : List Expr) (result : List Values.Text)
    (w : World) :=
  ∃ t u s, StringEdition.Listed .split ∧ Lookup h splitKey splitFn r t ∧
    StringCalls.Arguments (args.map Expr.code) t (arguments args) t ∧
    Gate t r (limit args) (.plain (sep args)) u ∧
    Strings.Coerced StringCalls.ops u r .string StringScripts.codec.asText (.normal s,w) ∧
    Values.Text.Representable s ∧ Fields s (.plain (sep args)) (limit args) result

theorem called {args : List Expr}
    (ok : Applied h r (.plain (sep args)) (limit args) result w) :
    Called h r args result w := by
  obtain ⟨t,u,s,listed,read,gate,coerce,repr,fields⟩ := ok
  exact ⟨t,u,s,listed,read,evaluated args t,gate,coerce,repr,fields⟩

theorem unused (x y : Expr) (more : List Expr) (h : World) (r : Objects.Value) :
    StringSplit.apply h r (.plain (sep (x :: y :: more))) (limit (x :: y :: more)) =
      StringSplit.apply h r (.plain x.value) y.value := rfl

end JsProof.Test262.StringSplitProbe
