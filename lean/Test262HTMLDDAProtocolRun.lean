import Test262HTMLDDAGetMethod
import Test262StringEditionRealm
import ObjectStringDispatchReturn

/-! The getter returns the branded object. GetMethod tests for
null/undefined and then for callability, so it must not reject the
value as falsy. The same object is the receiver of the call. The
global methods first perform a separate IsRegExp lookup. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAProtocol
open Objects
open GeneratorMeta (V guarded)
open HTMLDDAGetMethod
open Strings.Protocol (Method Input)
open StringEdition (symbol)

structure Program where
  method : Method
  expected : Values.Datum
  count : Values.Datum
  deriving Repr, Lean.ToExpr

def methodKey (m : Method) := Key.symbol (symbol m.hook)
def matchKey := Key.symbol (symbol .matching)
def input (m : Method) : Input := ⟨m,.primitive (.text []),tag,.undef⟩

def isRegExp (h : World) : V → Option (Outcome Trace Bool)
  | .object i => do
    let out ← HTMLDDAGetMethod.lookup h i matchKey
    out.bind fun v t => some (.normal (if v = .undef then false else HTMLDDA.truth slot v),t)
  | _ => some (.normal false,h)

def strings : Strings.Ops Trace :=
  ⟨StringScripts.codec,⟨HTMLDDAGetMethod.lookup,callable,HTMLDDAGetMethod.invoke⟩,
   Symbols.Constant.toPrimitive.id,isRegExp⟩

def ops : Strings.Protocol.Ops Trace := ⟨strings,symbol,fun _ _ _ => none⟩

def run (m : Method) : Option (V × World) := do
  let h ← install (methodKey m)
  let (.normal (some v),t) ← Strings.Protocol.run .es2025 ops (input m) h | none
  return (v,t)

def trace (m : Method) : Trace :=
  (if m.global then [.lookup slot matchKey] else []) ++
  [.lookup slot (methodKey m),.getter tag,.call tag (input m).actuals]

def count : Trace → Nat
  | [] => 0
  | .getter _ :: rest => count rest + 1
  | _ :: rest => count rest

theorem counted (m : Method) : count (trace m) = 1 := by cases m <;> rfl

theorem arguments (m : Method) :
    (input m).actuals = [.primitive (.text [])] ∨
    (input m).actuals = [.primitive (.text []),.undef] := by
  cases m <;> first | exact .inl rfl | exact .inr rfl

/-- Compute the full log independently of the Script's expected value
and expected counter. The sole increment is exact in binary64. -/
theorem outcome (m : Method) :
    (run m).map (fun pair => (pair.1,pair.2.extra)) =
      some ((.primitive .null : V),trace m) := by
  cases m <;> rfl

def Executed (m : Method) (v : V) (t : World) :=
  StringEdition.Listed m ∧
  (∃ h, Installed (methodKey m) h ∧
    Strings.Protocol.Executed .es2025 ops (input m) h (.normal (some v),t)) ∧
  (∃ before u, Get getter (logEvent before (.lookup slot (methodKey m))) slot
    (methodKey m) tag before.nodes.length (.normal tag,u) ∧
    HTMLDDA.call (logEvent u (.call tag (input m).actuals)) (input m).actuals =
      some (.normal v,t)) ∧
  v = .primitive .null ∧ t.extra = trace m ∧ count t.extra = 1

theorem executed {m v t} (ok : run m = some (v,t)) : Executed m v t := by
  have exactLog := outcome m
  rw [ok,Option.map_some] at exactLog
  obtain ⟨val,log⟩ := Prod.mk.inj (Option.some.inj exactLog)
  unfold run at ok
  obtain ⟨h,put,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    cases rest
    have dispatch := Strings.Protocol.run_iff.mp got
    refine ⟨StringEdition.listed _,⟨_,installed put,dispatch⟩,?_,val,log,log ▸ counted m⟩
    obtain ⟨before,f,u,read,_,_,called⟩ := dispatch.returned
    have hit := (HTMLDDAGetMethod.invoked called).1
    subst f
    refine ⟨before,u,looked_up read,?_⟩
    exact called
  · cases rest

def check (p : Program) : Bool := Id.run do
  let some (v,t) := run p.method | return false
  return Identity.same v (.primitive p.expected) &&
    Identity.same (.primitive (.number (.ofNat (count t.extra)))) (.primitive p.count)

def Verified (p : Program) :=
  Get getter initial hostId (GeneratorMeta.key "IsHTMLDDA") (.object hostId) 1
    (.normal tag,initial) ∧
  ∃ t, Executed p.method (.primitive p.expected) t ∧
    .number (Values.Number.ofNat (count t.extra)) = p.count

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run p.method with
  | none => rw [ran] at ok; cases ok
  | some pair =>
    obtain ⟨v,t⟩ := pair
    rw [ran] at ok
    obtain ⟨result,observed⟩ := Bool.and_eq_true_iff.mp ok
    have same := (Identity.same_iff _ _).mp result
    subst v
    exact ⟨published,_,executed ran,Objects.Value.primitive.inj ((Identity.same_iff _ _).mp observed)⟩

end JsProof.Test262.HTMLDDAProtocol
