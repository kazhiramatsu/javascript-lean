import Test262RegExpSplitSpeciesOps

/-! One Script retains all constructor and @@species writes. A
successful unasserted baseline call must itself complete normally.
The catch encloses only the call and its arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitSpecies
open Objects
open StringScripts (World)
open RegExpMatch (resolve Resolved resolved)
open RegExpProtocol (Kind)
open RegExpParts (Expected inspect Observed observed)

structure Row where
  update : Option Input
  subject : Option Values.Text
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  src : Source
  rows : List Row
  deriving Lean.ToExpr

def Site.path (s : Site) :=
  if s.pat.isSome then Kind.split.path s.id else Kind.split.loan

def Row.arg (r : Row) : Objects.Value :=
  match r.subject with
  | none => .undef
  | some text => .primitive (.text text)

def step (s : Site) (m : Mark) (h : World) (r : Row) : Option (Mark × World) := do
  let (n,t) ← change s m h r.update
  if resolve t s.path then
    let out ← RegExpSplit.run (s.ops n) t (.object s.id) r.arg .undef
    return (n,← inspect r.expected out)
  else none

def Step (s : Site) (m : Mark) (h : World) (r : Row) (n : Mark) (w : World) :=
  ∃ t out, Changed s m h r.update n t ∧ Resolved t s.path ∧
    RegExpSplit.Applied (s.ops n) t (.object s.id) r.arg .undef out ∧
    Observed r.expected out w

theorem stepped (ok : step s m h r = some (n,w)) : Step s m h r n w := by
  obtain ⟨⟨l,t⟩,made,hit⟩ := Assign.bind_some_iff.mp ok
  dsimp only at hit
  split at hit
  next yes =>
    obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨u,ok,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have run := RegExpSplit.run_iff.mp ran
    exact ⟨t,out,changed made,resolved yes,run,observed rfl run ok⟩
  next => cases hit

def run (s : Site) : Mark → World → List Row → Option World
  | _,h,[] => some h
  | m,h,r :: rest => do
    let (n,t) ← step s m h r
    run s n t rest

inductive Executed (s : Site) : Mark → World → List Row → World → Prop where
  | nil : Executed s m h [] h
  | cons : Step s m h r n t → Executed s n t rest u → Executed s m h (r :: rest) u

theorem executed (ok : run s m h rows = some u) : Executed s m h rows u := by
  induction rows generalizing h m with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [run] at ok
    obtain ⟨⟨n,t⟩,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih next)

def check (p : Program) :=
  match begin p.src with
  | none => false
  | some (s,t) => (run s none t p.rows).isSome

def Verified (p : Program) := ∃ s t u, Began p.src s t ∧ Executed s none t p.rows u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next s t made =>
    cases hit : run s none t p.rows with
    | none => rw [hit] at ok;cases ok
    | some u => exact ⟨s,t,u,began made,executed hit⟩

end JsProof.Test262.RegExpSplitSpecies
