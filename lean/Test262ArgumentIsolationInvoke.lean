import Test262ArgumentIsolationValues

/-! The existing argument setup is used after expressions at the call site have produced values, including an object reference. No aliased formal can arise in the strict case. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

structure Signature where
  strict : Bool
  formals : List String
  deriving Lean.ToExpr

def plan (sig : Signature) (locals : List Statement) : ArgumentScripts.Program :=
  ⟨sig.formals,[],locals⟩

def start (sig : Signature) (locals : List Statement) (h : DescriptorScripts.Store)
    (args : List V) : Option Frame := do
  let (.normal (.object i),t) ← DescriptorScripts.actuals h args | none
  return ArgumentScripts.setup sig.strict (plan sig locals) args t i

def Entered (sig : Signature) (locals : List Statement) (h : DescriptorScripts.Store)
    (args : List V) (m : Frame) :=
  ∃ i t, DescriptorScripts.actuals h args = some (.normal (.object i),t) ∧
    m = ArgumentScripts.setup sig.strict (plan sig locals) args t i

theorem entered {sig locals h args m} (ok : start sig locals h args = some m) :
    Entered sig locals h args m := by
  unfold start at ok
  obtain ⟨⟨v,t⟩,hit,r⟩ := unpack ok
  cases v with
  | normal x =>
    cases x with
    | object i => cases r;exact ⟨i,t,hit,rfl⟩
    | _ => cases r
  | _ => cases r

theorem aliases {sig locals h args m} (ok : Entered sig locals h args m) :
    m.links = (if sig.strict then [] else ArgumentScripts.aliases 0 sig.formals args) := by
  obtain ⟨_,_,_,rfl⟩ := ok
  rfl

theorem actual_id {sig locals h args m} (ok : Entered sig locals h args m) :
    m.id = h.nodes.length ∧ h.node m.id = none := by
  obtain ⟨i,t,got,rfl⟩ := ok
  unfold DescriptorScripts.actuals at got
  obtain ⟨_,_,done⟩ := unpack got
  cases done
  exact ⟨rfl,h.allocate_fresh (Arguments.visible DescriptorScripts.root args)⟩

theorem strict_unmapped {params locals h args m}
    (ok : Entered ⟨true,params⟩ locals h args m) : m.links = [] := aliases ok

theorem sloppy_one {name locals h x xs m}
    (ok : Entered ⟨false,[name]⟩ locals h (x::xs) m) : m.links = [⟨name,0⟩] := aliases ok

end JsProof.Test262.ArgumentIsolation
