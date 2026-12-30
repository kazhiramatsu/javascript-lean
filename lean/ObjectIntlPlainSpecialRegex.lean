import ObjectIntlSignLocale

/-!
ECMA-262 §22.2, RegExp.prototype.test without flags. The grammar
covers .*(Class|LeadSurrogate Class|...). It is sufficient for a
certified miss to eliminate the first consumed UTF-16 unit of every
alternative at every possible position. It is never sufficient for
the parser to fail or for one backtracking choice to fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainSpecial
open Values (Text)
namespace Scan
structure Interval where
  low : Nat
  high : Nat
  deriving Repr, Lean.ToExpr

def Interval.code (r : Interval) : Text := [r.low,45,r.high]

def endpoint (x : Nat) := decide (48 ≤ x ∧ x ≤ 57 ∨ 128 ≤ x ∧ x ≤ 65535)
def Interval.valid (r : Interval) :=
  endpoint r.low && endpoint r.high && decide (r.low ≤ r.high)

structure Branch where
  lead : Option Nat
  ranges : List Interval
  deriving Repr, Lean.ToExpr

def Branch.valid (b : Branch) :=
  (match b.lead with
    | none => true
    | some u => decide (0xd800 ≤ u ∧ u ≤ 0xdbff)) &&
  (!b.ranges.isEmpty) && b.ranges.all Interval.valid

def Branch.code (b : Branch) : Text :=
  b.lead.toList ++ [91] ++ b.ranges.flatMap Interval.code ++ [93]

def body : List Branch → Text
  | [] => []
  | [x] => x.code
  | x::y::ys => x.code ++ 124::body (y::ys)

def code (bs : List Branch) := [46,42,40] ++ body bs ++ [41]

def intervals : Nat → Text → Option (List Interval × Text)
  | _,93::t => some ([],t)
  | n+1,x::45::y::rest => do
    let (rs,t) ← intervals n rest
    return (⟨x,y⟩::rs,t)
  | _,_ => none

def branch : Text → Option (Branch × Text)
  | 91::rest => do
    let (rs,t) ← intervals 96 rest
    return (⟨none,rs⟩,t)
  | u::91::rest => do
    let (rs,t) ← intervals 96 rest
    return (⟨some u,rs⟩,t)
  | _ => none

def rest : Nat → Text → Option (List Branch)
  | 0,_ => none
  | n+1,s => do
    let (b,tail) ← branch s
    match tail with
    | [41] => return [b]
    | 124::t => return b::(← rest n t)
    | _ => none

def parse : Text → Option (List Branch)
  | 46::42::40::t => rest 20 t
  | _ => none

def Interval.test (u : Nat) (r : Interval) := decide (r.low ≤ u ∧ u ≤ r.high)
def First (b : Branch) (u : Nat) :=
  match b.lead with
  | none => b.ranges.any (Interval.test u)
  | some hi => decide (u = hi)

def dot (u : Nat) := u ≠ 10 ∧ u ≠ 13 ∧ u ≠ 8232 ∧ u ≠ 8233

def InClass (rs : List Interval) (u : Nat) := ∃ r ∈ rs, r.low ≤ u ∧ u ≤ r.high

inductive Consumes : Branch → Text → Prop where
  | single {rs u} : InClass rs u → Consumes ⟨none,rs⟩ [u]
  | double {rs u v} : InClass rs v → Consumes ⟨some u,rs⟩ [u,v]

def Match (bs : List Branch) (s : Text) :=
  ∃ before wild middle after, s = before ++ (wild ++ (middle ++ after)) ∧
  (∀ u ∈ wild, dot u) ∧ ∃ b ∈ bs, Consumes b middle

def absent (bs : List Branch) (s : Text) :=
  s.all fun u => bs.all fun b => !First b u

theorem memberHit {rs : List Interval} {u} (yes : InClass rs u) :
    rs.any (Interval.test u) = true := by
  obtain ⟨r,mem,contains⟩ := yes
  induction mem with
  | head tail => rw [List.any_cons,Interval.test,decide_eq_true contains];rfl
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem starts {b s} (hit : Consumes b s) : ∃ u ∈ s, First b u = true := by
  cases hit with
  | @single rs u yes =>
    exact ⟨u,.head _,memberHit yes⟩
  | double _ => exact ⟨_,.head _,decide_eq_true rfl⟩

theorem excludes {bs s} (ok : absent bs s = true) : ¬ Match bs s := by
  rintro ⟨before,wild,middle,after,eq,_,b,mem,hit⟩
  obtain ⟨u,atHead,first⟩ := starts hit
  have inside : u ∈ s := by
    rw [eq]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ atHead))
  have every := (Values.checked_all _ s).mp ok u inside
  have miss := (Values.checked_all _ bs).mp every b mem
  rw [first] at miss
  contradiction

end Scan

end JsProof.Objects.Intl.PlainSpecial
