import FlowClassStringLoopCall
import Test262StringCharLoop

/-! The second method receives its own receiver and two arguments.
    The upper endpoint i+1 is an evaluated addition. It does not
    update the source counter until the comparison succeeds. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCharLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (initial)
open StringCalls.LoopFlow (fixed)
variable {x y : Text} {i hi : Int} {t : World} {n : Nat}

def addOne (i : Int) : Code Int :=
  if i.natAbs ≤ 2^53 ∧ (i+1).natAbs ≤ 2^53 then .done (i+1)
  else .blocked "outside exact signed range"

theorem add_one (small : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) :
    Runs machine (addOne i) initial (i+1) initial ∧ Increment i := by
  rw [addOne,ite_eq_left (And.intro small next)]
  exact ⟨.done,increment small next⟩

def char (s : Text) (i : Int) : Code Datum :=
  StringCalls.LoopFlow.invoke (.position (.one .charAt)) (string s) (.done [numeric i])

def sub (s : Text) (i : Int) : Code Datum :=
  StringCalls.LoopFlow.invoke (.position (.span .substring)) (string s)
    ((addOne i).bind fun endAt => .done [numeric i,numeric endAt])

theorem left_call {d} (ok : CharAt x i d) :
    Runs machine (char x i) initial d initial :=
  StringCalls.LoopFlow.invoked (methods x x).2.2.1 (vs := [numeric i]) .done ok

theorem right_call {d} (small : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53)
    (ok : Substring y i d) : Runs machine (sub y i) initial d initial :=
  StringCalls.LoopFlow.invoked (methods y y).2.2.2 (vs := [numeric i,numeric (i+1)])
    (.bind (add_one small next).1 .done) ok

def test (x y : Text) (i : Int) : Code Unit :=
  (char x i).bind fun d =>
  (sub y i).bind fun e =>
  expectTrue (Harness.strict d e)

theorem test_iff (l : Strings.allowed x = true) (r : Strings.allowed y = true)
    (small : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) :
    Runs machine (test x y i) initial () t ↔ Tested x y i ∧ t = initial := by
  rw [test,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    have a := charAt l small
    have b := substring r small next
    obtain ⟨rfl,rfl⟩ := fixed first (left_call a)
    obtain ⟨_,_,second,finished⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := fixed second (right_call small next b)
    obtain ⟨strict,eq⟩ := (Confirms.test ..).run.mp finished
    exact ⟨⟨_,_,a,b,strict⟩,eq⟩
  rintro ⟨⟨_,_,a,b,strict⟩,rfl⟩
  exact ⟨_,_,left_call a,.bind (right_call small next b)
    ((Confirms.test ..).run.mpr ⟨strict,rfl⟩)⟩

end JsProof.Test262.StringCharLoop.WindowFlow
