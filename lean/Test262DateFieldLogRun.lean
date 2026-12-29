import Test262DateFieldConversions

/-! Field coercion finishes before calendar construction. The ignored
Date.UTC return value is still computed, and new Date must allocate a
fresh object even though the next statement only inspects the log. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldLog
open Objects Objects.Dates
open Values (Text)
open DateFieldRealm (initial Ready Called realm)
open Objects.Assign (bind_some_iff)

structure Program where
  locals : List Binding
  ctor : Bool
  arguments : List String
  expected : Text
  deriving Repr, Lean.ToExpr

def start (p : Program) := install p.locals (initial ([] : Text))

def fields (vs : List Epoch) := vs ++
  ([.invalid,.finite 0,.finite 1,.finite 0,.finite 0,.finite 0,.finite 0] : List Epoch).drop vs.length

def scope (p : Program) :=
  decide ((if p.ctor then 2 else 1) ≤ p.arguments.length ∧ p.arguments.length ≤ 7)

def check (p : Program) : Bool :=
  scope p && (run (start p).1 (start p).2 p.arguments).any fun result =>
    decide ((fields result.1).length = 7) && (DateFields.calendar (fields result.1)).isSome &&
    decide (result.2.heap.extra = p.expected)

inductive Complete : Bool → State → Epoch → State → Prop where
  | staticCall : Complete false w e w
  | created : DateRealm.Created realm w e i t → Complete true w e t

theorem complete {w : State} {e : Epoch} (ctor : Bool) (pre : Ready w) (valid : e.Valid) :
    ∃ t, Complete ctor w e t ∧ t.heap.extra = w.heap.extra := by
  cases ctor with
  | false => exact ⟨_,.staticCall,rfl⟩
  | true =>
    obtain ⟨i,t,obj⟩ := DateRealm.create pre.active valid
    exact ⟨t,.created obj,obj.extendsOld.1⟩

def Verified (p : Program) :=
  scope p = true ∧ Live (start p).1 (start p).2 ∧ Called (start p).2 p.ctor ∧
    ∃ vs w e t, Steps (start p).1 (start p).2 p.arguments vs w ∧
    (fields vs).length = 7 ∧ DateFields.Calendar (fields vs) e ∧ e.Valid ∧
    Complete p.ctor w e t ∧ t.heap.extra = p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨admitted,hit⟩ := Bool.and_eq_true_iff.mp ok
  have pre : Live (start p).1 (start p).2 :=
    (installed (DateFieldRealm.ready ([] : Text)) p.locals).2
  cases runOK : run (start p).1 (start p).2 p.arguments with
  | none => rw [runOK] at hit; cases hit
  | some pair =>
    obtain ⟨vs,w⟩ := pair
    rw [runOK] at hit
    obtain ⟨ok,observed⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨history,post⟩ := ran pre runOK
    cases time : DateFields.calendar (fields vs) with
    | none => rw [time] at ok;cases ok
    | some e =>
      obtain ⟨civil,valid⟩ := DateFields.computed time
      obtain ⟨t,made,kept⟩ := complete p.ctor post.1 valid
      exact ⟨admitted,pre,pre.1.call _,vs,w,e,t,history,of_decide_eq_true size,civil,
        valid,made,kept.trans (of_decide_eq_true observed)⟩

end JsProof.Test262.DateFieldLog
