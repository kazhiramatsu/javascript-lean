import Test262ClassFreshParse
import Test262ClassFreshCall

/-!
Synchronous class definitions, factories, rebinding and private
access. The trace records both evaluated assertion operands in order.
SameValue on objects compares allocation identities. For primitive
operands the corresponding pinned assert.js contract follows below.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

inductive Event where
  | effect
  | caught
  | compared (same : Bool) (left right : V)
  deriving Repr, DecidableEq

def Compared (same : Bool) (x y : V) : Prop := decide (x = y) = same

theorem Compared.primitive {same x y}
    (ok : Compared same (.primitive x) (.primitive y)) :
    Harness.Returns (some same) x y := by
  apply (Harness.accepts_iff _ _ _).mp
  rw [Harness.accepts,decide_eq_true_eq]
  have eq : decide (Objects.Value.primitive x = .primitive y) = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨Objects.Value.primitive.inj,congrArg Objects.Value.primitive⟩
  exact eq.symm.trans ok

theorem Compared.identity {x y} (ok : Compared true (.object x) (.object y)) :
    x = y := Objects.Value.object.inj (of_decide_eq_true ok)

theorem Compared.different {x y} (ok : Compared false (.object x) (.object y)) :
    x ≠ y := fun eq => of_decide_eq_false ok (congrArg Objects.Value.object eq)

def step (p : Program) (w : World) : Cmd → Option (Event × World)
  | .declare d => do return (.effect,← d.start w)
  | .bind name expr => do
    let (.normal v,after) ← expr.eval p.factory w | none
    return (.effect,after.bind name v)
  | .action q => do
    let (.normal _,after) ← q.invoke w | none
    return (.effect,after)
  | .throws q => do
    let (.typeError,after) ← q.invoke w | none
    return (.caught,after)
  | .compare same left right => do
    let (.normal x,next) ← left.eval p.factory w | none
    let (.normal y,after) ← right.eval p.factory next | none
    if decide (x = y) = same then return (.compared same x y,after)
    else none

inductive Passed (p : Program) (w : World) : Cmd → Event → World → Prop where
  | declare : Definition.start d w = some after → Passed p w (.declare d) .effect after
  | bind : Expr.eval p.factory w e = some (.normal v,after) →
      Passed p w (.bind key e) .effect (after.bind key v)
  | action : Invoked q w (.normal v,after) → Passed p w (.action q) .effect after
  | throws : Invoked q w (.typeError,after) → Passed p w (.throws q) .caught after
  | compared : Expr.eval p.factory w l = some (.normal x,next) →
      Expr.eval p.factory next r = some (.normal y,after) → Compared same x y →
      Passed p w (.compare same l r) (.compared same x y) after

theorem passed {p w c evt next} (ok : step p w c = some (evt,next)) :
    Passed p w c evt next := by
  cases c with
  | declare d =>
    rw [step] at ok
    obtain ⟨after,ran,ok⟩ := splitBind ok
    cases ok
    exact .declare ran
  | bind name e =>
    rw [step] at ok
    obtain ⟨⟨status,after⟩,ran,ok⟩ := splitBind ok
    cases status with
    | normal _ => cases ok; exact .bind ran
    | _ => cases ok
  | action q =>
    rw [step] at ok
    obtain ⟨⟨status,after⟩,ran,ok⟩ := splitBind ok
    cases status with
    | normal _ => cases ok; exact .action (invoked ran)
    | _ => cases ok
  | throws q =>
    rw [step] at ok
    obtain ⟨⟨status,after⟩,ran,ok⟩ := splitBind ok
    cases status with
    | typeError => cases ok; exact .throws (invoked ran)
    | _ => cases ok
  | compare same left right =>
    rw [step] at ok
    obtain ⟨⟨status,mid⟩,first,ok⟩ := splitBind ok
    cases status with
    | normal x =>
      obtain ⟨⟨out,after⟩,last,ok⟩ := splitBind ok
      cases out with
      | normal y =>
        change (if decide (x = y) = same then some (Event.compared same x y,after)
          else none) = some (evt,next) at ok
        split at ok
        · rename_i yes
          cases ok
          exact .compared first last yes
        · cases ok
      | _ => cases ok
    | _ => cases ok

def execute (p : Program) (w : World) : List Cmd → Option (List Event × World)
  | [] => some ([],w)
  | c :: rest => do
    let (event,next) ← step p w c
    let (tail,final) ← execute p next rest
    return (event :: tail,final)

inductive Completes (p : Program) : World → List Cmd → List Event → World → Prop where
  | done : Completes p w [] [] w
  | next : Passed p w c event after → Completes p after rest tail final →
      Completes p w (c :: rest) (event :: tail) final

theorem completed {p w cs events final} (ok : execute p w cs = some (events,final)) :
    Completes p w cs events final := by
  induction cs generalizing w events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.at_cmd {p w pre c post events final}
    (run : Completes p w (pre ++ c :: post) events final) :
    ∃ before first evt after last, Completes p w pre first before ∧
      Passed p before c evt after ∧ Completes p after post last final ∧
      events = first ++ evt :: last := by
  induction pre generalizing w events with
  | nil =>
    cases run with
    | next check rest => exact ⟨_,[],_,_,_,.done,check,rest,rfl⟩
  | cons a pre ih =>
    rw [List.cons_append] at run
    cases run with
    | next start rest =>
      obtain ⟨before,first,evt,after,last,left,check,right,order⟩ := ih rest
      cases order
      exact ⟨_,_ :: first,_,_,_,.next start left,check,right,rfl⟩

theorem Completes.at_throws {p w pre q post events final}
    (run : Completes p w (pre ++ .throws q :: post) events final) :
    ∃ before first after last, Completes p w pre first before ∧
      Invoked q before (.typeError,after) ∧ Completes p after post last final ∧
      events = first ++ .caught :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | throws ran => exact ⟨_,_,_,_,left,ran,right,order⟩

theorem Completes.at_compare {p w pre same l r post events final}
    (run : Completes p w (pre ++ .compare same l r :: post) events final) :
    ∃ before first x mid y after last, Completes p w pre first before ∧
      l.eval p.factory before = some (.normal x,mid) ∧
      r.eval p.factory mid = some (.normal y,after) ∧ Compared same x y ∧
      Completes p after post last final ∧
      events = first ++ .compared same x y :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | compared earlier later eq => exact ⟨_,_,_,_,_,_,_,left,earlier,later,eq,right,order⟩

def Program.run (p : Program) := execute p {} p.cmds
def Program.check (p : Program) : Bool := p.run.isSome
def Program.success (p : Program) : Prop :=
  ∃ events final, Completes p {} p.cmds events final

theorem Program.sound {p : Program} (ok : p.check = true) : p.success := by
  rw [check] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok
  | some result =>
    rcases result with ⟨events,final⟩
    exact ⟨events,final,completed ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.cmds.any Cmd.assertion = true ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,observable (parsed read).2,Program.sound ok⟩
end JsProof.Test262.Classes.Fresh
