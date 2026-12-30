import Test262StringPatternTemplateCall

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringPatternTemplate
open Objects
open StringScripts (World)
open StringPatternBorrow (initial)
open StringPatternReplace
open Values (Text)
open RegExpProtocol (Instance)

structure Row where
  expr : Expr
  want : Text
  deriving Lean.ToExpr

def step (s : Text) (r : Instance) (h : World) (q : Row) : Option World := do
  let u ← locate s h
  let (v,w) ← evaluate u q.expr
  let (out,t) ← invoke (StringPattern.matchesOps r) r w s v
  guard (decide (out = q.want))
  return t

def Step (s : Text) (r : Instance) (h : World) (q : Row) (t : World) :=
  ∃ u v w, Located s h u ∧ Evaluated u q.expr v w ∧
    Invoked (StringPattern.matchesOps r) r w s v q.want t

theorem stepped (ok : step s r h q = some t) : Step s r h q t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨out,_⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
  have eq : out = q.want := of_decide_eq_true (GeneratorMeta.guarded same)
  subst out;cases done
  exact ⟨_,_,_,located read,evaluated arg,invoked call⟩

def run (s : Text) (r : Instance) : World → List Row → Option World
  | h,[] => some h
  | h,q::qs => do run s r (← step s r h q) qs

inductive Runs (s : Text) (r : Instance) : World → List Row → World → Prop where
  | done : Runs s r h [] h
  | more : Step s r h q t → Runs s r t qs u → Runs s r h (q::qs) u

theorem runs (ok : run s r h qs = some t) : Runs s r h qs t := by
  induction qs generalizing h with
  | nil => cases ok;exact .done
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨_,one,done⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih done)

structure Program where
  text : Text
  regexp : Source
  rows : List Row
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  guard (StringPattern.charRange p.text && p.text.length ≤ 192 && !p.rows.isEmpty)
  let (r,h) ← prepare initial p.regexp
  run p.text r h p.rows

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ r h t, Prepared initial p.regexp r h ∧ Runs p.text r h p.rows t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some t =>
    obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp res
    obtain ⟨⟨_,_⟩,made,done⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,prepared made,runs done⟩

end JsProof.Test262.StringPatternTemplate
