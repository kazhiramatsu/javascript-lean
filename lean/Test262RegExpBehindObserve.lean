import Test262RegExpBehindBinding

/-! After executing both methods, observe the actual null result,
the match object's identity, or its first numbered capture by Get. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Objects
open Values (Text)
open PrimitiveHome (key)
open RegExpTemplate (text)
open StringScripts (World getter)

inductive Expected where
  | missing
  | found
  | saved (s : Text)
  deriving Lean.ToExpr

def observe (h : World) : Objects.Value → Expected → Option World
  | .primitive .null,.missing => some h
  | .object _,.found => some h
  | .object i,.saved s => do
    let (.normal v,t) ← get getter h i (key "1") (.object i) 3 | none
    if v = text s then return t else none
  | _,_ => none

inductive Observed (h : World) : Objects.Value → Expected → World → Prop where
  | missing : Observed h (.primitive .null) .missing h
  | found : Objects.Value.object i ≠ .primitive .null → Observed h (.object i) .found h
  | saved : Get getter h i (key "1") (.object i) 3 (.normal (text s),t) →
      Observed h (.object i) (.saved s) t

theorem observed (ok : observe h v q = some t) : Observed h v q t := by
  unfold observe at ok
  split at ok
  next => cases ok;exact .missing
  next => cases ok;exact .found (by intro eq;cases eq)
  next =>
    obtain ⟨⟨a,u⟩,read,last⟩ := Assign.bind_some_iff.mp ok
    cases a with
    | normal value =>
      dsimp only at last
      split at last
      next eq =>
        subst value
        cases last
        exact .saved (get_iff.mpr read)
      next => cases last
    | throwValue | typeError => cases last
  next => cases ok

structure Row where
  input : Input
  source : Text
  flags : Text
  want : Expected
  deriving Lean.ToExpr

def execute (v : Binding) (h : World) : List Row → Option World
  | [] => some h
  | c :: cs => do
    let (s,a) ← resolve v h c.input
    let (result,b) ← call ⟨s,c.source,c.flags⟩ a
    let t ← observe b result c.want
    execute v t cs

inductive Ran (v : Binding) : World → List Row → World → Prop where
  | empty : Ran v h [] h
  | cons : Resolved h v c.input s a → Called ⟨s,c.source,c.flags⟩ a result b →
      Observed b result c.want t → Ran v t cs u → Ran v h (c :: cs) u

theorem executed (ok : execute v h rows = some t) : Ran v h rows t := by
  induction rows generalizing h with
  | nil => cases ok;exact .empty
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨⟨s,a⟩,base,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,b⟩,invoke,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨t,obs,rest⟩ := Assign.bind_some_iff.mp last
    exact .cons (resolved base) (called invoke) (observed obs) (ih rest)

end JsProof.Test262.RegExpBehind
