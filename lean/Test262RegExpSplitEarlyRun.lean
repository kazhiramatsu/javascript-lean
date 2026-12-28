import Test262RegExpSplitEarlyInit
import ObjectRegExpSplitEarly

/-! A checked early failure is insensitive to the implementation of
the species constructor and preserves the post-exception heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitEarly
open Objects
open RegExpSplitRealm (loan initial)
open RegExpMatch (resolve Resolved resolved Construct)
open StringScripts (World State)

structure Row where
  source : Source
  harness : Bool
  deriving Lean.ToExpr

abbrev Program := List Row

def ops (c : Context) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations c.realm.scope none (fun _ _ _ _ => none),
   fun _ => RegExpQuery.ops none [],1,RegExpParts.budget,512⟩

def step (h : World) (r : Row) : Option World := do
  let c ← setup h r.source
  if resolve c.realm.heap loan then
    let (i,t) := c.receiver
    let out ← RegExpSplit.run (RegExpSplit.early (ops c)) t (.object i) .undef .undef
    RegExpProtocol.inspect (.failure r.harness) out
  else none

def Step (h : World) (r : Row) (w : World) :=
  ∃ c out, Ready h r.source c ∧ Resolved c.realm.heap loan ∧
    (∀ impl : Construct, RegExpSplit.Applied {(ops c) with realm.construct := impl}
       c.receiver.2 (.object c.receiver.1) .undef .undef out) ∧
    RegExpProtocol.Observed (.failure r.harness) out w

theorem stepped (ok : step h r = some w) : Step h r w := by
  obtain ⟨c,start,hit⟩ := Assign.bind_some_iff.mp ok
  dsimp only at hit
  split at hit
  next yes =>
    obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨c,out,ready start,resolved yes,fun impl =>
      RegExpSplit.run_iff.mp (RegExpSplit.independent ran impl),RegExpProtocol.observed done⟩
  next => cases hit

def run : World → Program → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step h r
    run t rest

inductive Executed : World → Program → World → Prop where
  | nil : Executed h [] h
  | cons : Step h r t → Executed t rest u → Executed h (r :: rest) u

theorem executed (ok : run h rows = some u) :
    Executed h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [run] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih next)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Executed initial p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run initial p with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,executed hit⟩

end JsProof.Test262.RegExpSplitEarly
