import Test262StringPatternObjectCall
import Test262StringPatternValues

/-! Repeated assertions keep the conversion object and the updated
heap. A catch assertion requires a thrown value. Completing normally
and throwing the fresh harness error cannot equal a primitive. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringPatternObject
open Objects
open Values (Text Datum)
open StringScripts (World State)
open StringPattern (Method)
open StringPatternValues (Field Read read read_ok)

inductive Projection where
  | result
  | field (k : Field)
  | caught
  deriving Lean.ToExpr

def project : Projection → Outcome State Objects.Value → Option Objects.Value
  | .result,(.normal v,_) => some v
  | .field k,(.normal (.object i),t) => read t i (k.key 0)
  | .caught,(.throwValue v,_) => some v
  | _,_ => none

inductive Observed : Projection → Outcome State Objects.Value → Objects.Value → Prop where
  | result : Observed .result (.normal v,t) v
  | field : Read t i (k.key 0) v → Observed (.field k) (.normal (.object i),t) v
  | caught : Observed .caught (.throwValue v,t) v

theorem observed (ok : project p out = some v) : Observed p out v := by
  obtain ⟨c,t⟩ := out
  cases p with
  | result => cases c <;> cases ok;exact .result
  | caught => cases c <;> cases ok;exact .caught
  | field =>
    cases c with
    | normal x =>
      cases x with
      | object => exact .field (read_ok ok)
      | _ => cases ok
    | _ => cases ok

theorem error_differs (i : ObjectId) (d : Datum) :
    ArraySearch.equal .indexOf (.object i) (.primitive d) = false := rfl

structure Row where
  method : Method
  projection : Projection
  want : Datum
  deriving Lean.ToExpr

def step (x : Stored) (v : Objects.Value) (h : World) (r : Row) : Option World := do
  let out ← call r.method x h v
  let y ← project r.projection out
  guard (ArraySearch.equal .indexOf y (.primitive r.want))
  return out.2

def Step (x : Stored) (v : Objects.Value) (h : World) (r : Row) (t : World) :=
  ∃ c y, Called r.method x h v (c,t) ∧ Observed r.projection (c,t) y ∧
    ArraySearch.equal .indexOf y (.primitive r.want) = true

theorem stepped (ok : step x v h r = some t) : Step x v h r t := by
  obtain ⟨⟨c,u⟩,invoked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,pass,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,called invoked,observed seen,GeneratorMeta.guarded pass⟩

def run (x : Stored) (v : Objects.Value) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do run x v (← step x v h r) rs

inductive Runs (x : Stored) (v : Objects.Value) : World → List Row → World → Prop where
  | done : Runs x v h [] h
  | more : Step x v h r t → Runs x v t rs u → Runs x v h (r::rs) u

theorem runs (ok : run x v h rs = some t) : Runs x v h rs t := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨_,one,done⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih done)

structure Program where
  argument : Argument
  subject : Text
  boxed : Bool
  rows : List Row
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  guard (StringPattern.charRange p.subject && p.subject.length ≤ 192 && !p.rows.isEmpty)
  let (x,h) ← store p.argument
  let (v,t) ← receive p.subject h p.boxed
  run x v t p.rows

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ x h v t u, Installed p.argument x h ∧ Received p.subject h p.boxed v t ∧
    Runs x v t p.rows u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some u =>
    obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp res
    obtain ⟨⟨x,h⟩,arg,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨⟨v,t⟩,recv,done⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,_,_,installed arg,received recv,runs done⟩

end JsProof.Test262.StringPatternObject
