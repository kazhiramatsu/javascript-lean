import Test262StringGuardRealm

/-! Arguments are evaluated before the guard. An unused /./ is still
allocated and branded. No String conversion, IsRegExp, GetMethod,
normalization or locale operation can run after the failure. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringGuard
open Objects
open StringRegExp (create)

inductive Arg where
  | literal (d : Values.Datum)
  | dot
  deriving Repr, Lean.ToExpr

def args (r : StringRegExp.Realm) : List Arg → List Objects.Value × StringRegExp.Realm
  | [] => ([],r)
  | .literal d :: xs =>
    let (vs,t) := args r xs
    (.primitive d :: vs,t)
  | .dot :: xs =>
    let (i,s) := create r .dot
    let (vs,t) := args s xs
    (.object i :: vs,t)

inductive Evaluated : StringRegExp.Realm → List Arg → List Objects.Value → StringRegExp.Realm → Prop where
  | done : Evaluated r [] [] r
  | literal : Evaluated r xs vs t → Evaluated r (.literal d :: xs) (.primitive d :: vs) t
  | dot : create r .dot = (i,s) → r.heap.node i = none →
      s.heap.node i = some StringRegExp.Literal.dot.node →
      StringRegExp.brand s.slots s.heap i = true → Evaluated s xs vs t →
      Evaluated r (.dot :: xs) (.object i :: vs) t

theorem evaluated (r : StringRegExp.Realm) (xs : List Arg) :
    Evaluated r xs (args r xs).1 (args r xs).2 := by
  induction xs generalizing r with
  | nil => exact .done
  | cons x xs ih =>
    cases x with
    | literal => exact .literal (ih _)
    | dot =>
      obtain ⟨fresh,node⟩ := StringRegExp.fresh r .dot
      exact .dot rfl fresh node (StringRegExp.created r) (ih _)

theorem Evaluated.preserves {r t : StringRegExp.Realm}
    (done : Evaluated r xs vs t) (ok : Standard m r.heap) : Standard m t.heap := by
  induction done with
  | done => exact ok
  | literal _ ih => exact ih ok
  | dot eq _ _ _ _ ih =>
    cases eq
    exact ih (stable ok StringRegExp.Literal.dot.node)

structure Program where
  method : Method
  first : List Arg
  rest : List (List Arg)
  deriving Repr, Lean.ToExpr

def run (r : StringRegExp.Realm) : List (List Arg) → Bool
  | [] => true
  | xs :: rest =>
    let (vs,t) := args r xs
    Strings.nullish (Strings.Require.receiver vs) && run t rest

def Rejects (m : Method) (h : StringScripts.World) (vs : List Objects.Value) :=
  Strings.Require.Immediate h vs ∧
    ∀ p, m = .protocol p →
      ∀ ops ed pattern extra, Strings.Protocol.Executed ed ops
        ⟨p,Strings.Require.receiver vs,pattern,extra⟩ h (.typeError,h)

inductive Attempts (m : Method) : StringRegExp.Realm → List (List Arg) → Prop where
  | done : Attempts m r []
  | next : Methods m r.heap → Evaluated r xs vs t → Rejects m t.heap vs →
      Attempts m t rest → Attempts m r (xs :: rest)

theorem ran {r : StringRegExp.Realm} (ok : Standard m r.heap)
    (yes : run r calls = true) : Attempts m r calls := by
  induction calls generalizing r with
  | nil => exact .done
  | cons xs rest ih =>
    have actual := evaluated r xs
    change (Strings.nullish (Strings.Require.receiver (args r xs).1) &&
      run (args r xs).2 rest) = true at yes
    obtain ⟨bad,more⟩ := (Bool.and_eq_true ..).mp yes
    have immediate : Strings.Require.Immediate (args r xs).2.heap (args r xs).1 :=
      Strings.Require.immediate_iff.mpr bad
    exact .next (methods ok) actual
      ⟨immediate,fun p _ ops ed => Strings.Require.protocol immediate ops ed p⟩
      (ih (actual.preserves ok) more)

def check (p : Program) := run (initial p.method) (p.first :: p.rest)
def Verified (p : Program) := Attempts p.method (initial p.method) (p.first :: p.rest)

theorem verified (ok : check p = true) : Verified p := ran (pristine _) ok

end JsProof.Test262.StringGuard
