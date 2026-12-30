import Test262StringPatternPair
import Test262StringPatternObjectRun

/-! A simple immediate return, an object passed to String, or a
literal receiver. Method lookup precedes evaluation of its argument.
The second call, if present, is on a literal with the prior heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternDirect
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPatternPair (Argument)
open StringPattern (Method)

inductive Subject where
  | direct (s : StringPatternPair.Input)
  | immediate (s : Text)
  deriving Lean.ToExpr

def returning (s : Text) : StringScripts.Body := ⟨none,.give (.atom (.datum (.text s)))⟩

def receive : Subject → Option (Objects.Value × World)
  | .direct a => StringPatternPair.receive a
  | .immediate s => do
    guard (StringPattern.charRange s && s.length ≤ 192)
    let t := (StringPattern.initial.allocate StringPatternPair.closure).2
    let (.normal x,u) ← StringScripts.invoke (returning s) t | none
    return (x,u)

inductive Received : Subject → Objects.Value → World → Prop where
  | direct : StringPatternPair.Received a v t → Received (.direct a) v t
  | immediate {t : World} : StringPattern.initial.node i = none →
      t.node i = some StringPatternPair.closure →
      StringScripts.invoke (returning s) t = some (.normal (.primitive (.text s)),t) →
      Received (.immediate s) (.primitive (.text s)) t

theorem received (ok : receive a = some (v,t)) : Received a v t := by
  cases a with
  | direct => exact .direct (StringPatternPair.received ok)
  | immediate s =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .immediate (StringPattern.initial.allocate_fresh StringPatternPair.closure)
      (StringPattern.initial.node_allocate StringPatternPair.closure) rfl

structure Invocation where
  method : Method
  arg : Argument
  deriving Lean.ToExpr

def call (h : World) (v : Objects.Value) (inv : Invocation) :
    Option (Objects.Value × World) := do
  let (.normal (.object i),t) ← inv.method.lookup h v | none
  guard (decide (i = inv.method.owner))
  let (d,b) := StringPatternPair.evaluate t inv.arg
  let (.normal x,u) ← StringPattern.fallback inv.method b v d | none
  return (x,u)

def Called (h : World) (v : Objects.Value) (inv : Invocation) (x : Objects.Value) (u : World) :=
  ∃ t d b, StringPattern.Selected inv.method h v t ∧ StringPatternPair.Evaluated t inv.arg d b ∧
    StringPattern.Fallback inv.method b v d (.normal x,u)

theorem called (ok : call h v inv = some (x,u)) : Called h v inv x u := by
  obtain ⟨⟨c,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal w =>
    cases w with
    | object i =>
      obtain ⟨_,id,left⟩ := Assign.bind_some_iff.mp rest
      have eq : i = inv.method.owner := of_decide_eq_true (GeneratorMeta.guarded id)
      subst i
      obtain ⟨⟨z,b⟩,ran,done⟩ := Assign.bind_some_iff.mp left
      cases z <;> cases done
      exact ⟨_,_,_,StringPattern.selected read,StringPatternPair.evaluated t inv.arg,
        StringPattern.fellBack ran⟩
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternDirect
