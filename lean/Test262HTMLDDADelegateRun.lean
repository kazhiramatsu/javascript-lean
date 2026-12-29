import Test262HTMLDDADelegateYield

/-! for-of performs IteratorClose with a non-throw completion. The
payload of that completion is the saved break. A primitive return
result takes precedence over the saved break. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADelegate
open Objects
open HTMLDDAGetMethod (World tag getter initial hostId root)
open HTMLDDAIterator (iteratorKey)
open Assignment.Closing
open YieldDelegate (Trace resume)
open GeneratorMeta (key)

inductive Reason where
  | breakLoop

def savedBreak : Objects.Completion Reason := .normal .breakLoop
def savedRecord : Iteration.Record := ⟨iter,.object nextId⟩
def closed := HTMLDDAIterator.after (advanced .leave) iter

def loop : Option (Outcome HTMLDDAGetMethod.Trace Reason) := do
  let h := home .leave
  let ops := hooks .leave
  let (.normal (.object fn),u) ← Objects.get ops.call h iter iteratorKey self h.nodes.length | none
  let (.normal j,v) := Iteration.requireObject
    (Keyed.Constructor.call ops u iter [] (.object fn)) | none
  let (.normal recd,w) ← Iteration.direct ops v j | none
  let (.item _,t) ← Iteration.step ops true recd w | none
  close ops t j savedBreak

def Broken : Prop :=
  let h := home .leave
  let ops := hooks .leave
  Get ops.call h iter iteratorKey self h.nodes.length (.normal (.object methodId),h) ∧
  Keyed.Constructor.call ops h iter [] (.object methodId) = (.normal self,h) ∧
  Iteration.Captured ops h iter (.normal savedRecord,h) ∧
  Iteration.step ops true savedRecord h = some (.item .undef,advanced .leave) ∧
  Closed ops (advanced .leave) iter savedBreak (.typeError,closed) ∧
  closed.extra = [.call self []] ∧ loop = some (.typeError,closed)

theorem break_close : Broken :=
  ⟨get_iff.mpr rfl,rfl,Iteration.direct_iff.mp rfl,rfl,close_iff.mp rfl,rfl,rfl⟩

def Delegated (f : Form) : Prop :=
  Trace (host f) (home f) (.method iter) (suspended f) ∧
  Trace (host f) (suspended f).state (resume record (request f)) (stopped f) ∧
  (suspended f).outcome = .yield record (number f) ∧
  (stopped f).outcome = .abrupt (.typeError (stopSite f)) ∧
  updates ((suspended f).events ++ (stopped f).events) = 0 ∧
  (stopped f).state.extra = [.call self [blank]]

theorem forwarding (f : Form) : Delegated f :=
  ⟨initial_yield f,forwarded f,only_method f (initial_yield f) (forwarded f)⟩

def result : Branch → Option (Bool × Bool)
  | .loop => match loop with
    | some (.typeError,_) => some (true,false)
    | _ => none
  | .delegate f => delegated f

def check (p : Program) : Bool :=
  decide (result p.branch = some (p.typeError,p.expectedUpdate))

theorem result_exact (b : Branch) : result b = some (true,false) := by
  cases b with
  | loop => rfl
  | delegate f => exact delegated_reports f

def Verified (p : Program) : Prop :=
  Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1 (.normal tag,initial) ∧
  p.typeError = true ∧ p.expectedUpdate = false ∧
  match p.branch with
  | .loop => Broken
  | .delegate f => Delegated f

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have pair := of_decide_eq_true ok
  rw [result_exact] at pair
  obtain ⟨t,u⟩ := Prod.mk.inj (Option.some.inj pair)
  refine ⟨HTMLDDAGetMethod.published,t.symm,u.symm,?_⟩
  cases p.branch with
  | loop => exact break_close
  | delegate f => exact forwarding f

end JsProof.Test262.HTMLDDADelegate
