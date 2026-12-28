import Test262RegExpGlobalPrintStep

/-! Two consecutive literal allocations in the same realm.
Only the second has its own exec property. Its fresh closure
captures the actual counter, and the descriptor setup precedes
creation of that closure. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobalPrint
open Objects
open StringScripts (World getter)
open RegExpGlobal (reset Receiver Called)
open RegExpMatchReject (written)
open StringMatchIterator (builtinExec)
open RegExpSyntax (Literal)

structure Program where
  original : Literal
  first : List Probe
  next : Literal
  body : RegExpGlobal.Function
  second : List Probe
  deriving Lean.ToExpr

def proceed (p : Program) (h : World) : Option World := do
  let (r,t) ← make (reset p.body h) p.next
  let (fn,u) := RegExpGlobal.begin t
  if fn ≠ builtinExec ∧ fn ≠ hostId then
    let w ← RegExpGlobal.assign fn r u
    run r (.custom fn p.body) w p.second
  else none

def Continued (p : Program) (h z : World) :=
  ∃ r t fn u w, Made (reset p.body h) p.next r t ∧
    RegExpGlobal.begin t = (fn,u) ∧ t.node fn = none ∧ fn ≠ hostId ∧
    Objects.Set getter u r.id RegExpExec.execKey (.object fn) (.object r.id) 3 (.normal true,w) ∧
    (∀ i s base out, RegExpExec.call (RegExpGlobal.ops fn p.body r).exec i s (.object fn) base =
      some out → Called p.body base out) ∧
    Trace r (.custom fn p.body) w p.second z

theorem continued (ok : proceed p h = some z) : Continued p h z := by
  obtain ⟨⟨r,t⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next disjoint =>
    obtain ⟨w,set,done⟩ := Assign.bind_some_iff.mp rest
    refine ⟨r,t,_,_,w,made init,rfl,t.allocate_fresh (StringScripts.proto
      RegExpIterator.functionPrototype),disjoint.2,written set,?_,trace done⟩
    exact fun _ _ _ _ called => RegExpGlobal.custom disjoint.1 called
  next => cases rest

def execute (p : Program) : Option World := do
  let h ← preamble
  let (r,t) ← make h p.original
  let u ← run r .original t p.first
  proceed p u

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ h r t u z, Assigned h ∧ Made h p.original r t ∧
    Trace r .original t p.first u ∧ Continued p u z

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some z =>
    rw [execute] at hit
    obtain ⟨h,host,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨r,t⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,run,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨h,r,t,u,z,assigned host,made first,trace run,continued done⟩

end JsProof.Test262.RegExpGlobalPrint
